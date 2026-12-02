import Certificates.E6Direct

namespace E6Replay
open Polynomial

private def neighbours (g : Graph) (v : Nat) : Check Labels :=
  (g.star v).mapM fun d => do get g.inc (← get g.partner d)

/-- Propose a vertex bijection by extending from the most constrained
unmatched vertex. The caller checks the dart isomorphism independently. -/
private def matchVertices (adjA adjB : List (Nat × Labels)) (colA colB : Signs)
    (assigned : LabelMap) (free : Labels) : Labels → Option LabelMap
  | [] => some assigned
  | v::vs => Id.run do
    let adjacent := (adjA.lookup v).getD []
    for w in free do
      if colA.lookup v != colB.lookup w then continue
      let other := (adjB.lookup w).getD []
      if adjacent.length != other.length || !assigned.all
          (fun (x,y) => adjacent.contains x == other.contains y) then continue
      if let some m := matchVertices adjA adjB colA colB ((v,w)::assigned) (free.erase w) vs then
        return some m
    return none

private def searchOrder (adj : List (Nat × Labels)) : Labels := Id.run do
  let mut order := []
  let mut rest := adj.map Prod.fst
  for _ in List.range rest.length do
    let score := fun v => ((adj.lookup v).getD []).countP order.contains
    let best := rest.foldl (fun b v => if score v > score b then v else b) rest.head!
    order := order ++ [best]
    rest := rest.erase best
  return order

/-- Propose a colour-respecting vertex bijection, lift it to the darts of
simple graphs, then check incidence and partners on the full domains. -/
private def simpleIso (a b : Graph) (ca cb : Signs) : Check (LabelMap × LabelMap) := do
  let adj := fun (g : Graph) => g.vertices.mapM fun v => do return (v,← neighbours g v)
  let aa ← adj a
  let bb ← adj b
  let some vm := matchVertices aa bb ca cb [] b.vertices (searchOrder aa)
    | throw "no colour-preserving vertex bijection"
  let mut dm := []
  for (d,v) in a.inc do
    let w ← get vm v
    let u ← get vm (← get a.inc (← get a.partner d))
    let [e] ← (b.star w).filterM (fun e => do
      return (← get b.inc (← get b.partner e)) == u)
      | throw "top-degree graph must be simple"
    dm := (d,e)::dm
  checkIso a b dm vm
  return (dm,vm)

/-- Check the transported sign on every dart of the closed cubic result. -/
def orientedIso (a b : Contribution) : Check (LabelMap × LabelMap) := do
  let cols := fun (t : Contribution) => t.graph.vertices.mapM fun v => do
    return (v,← signAt t.signs (t.graph.star v).head!)
  let (dm,vm) ← simpleIso a.graph b.graph (← cols a) (← cols b)
  for (d,e) in dm do
    ensure ((← signAt a.signs d) == (← signAt b.signs e)) "isomorphism reverses a dart"
  return (dm,vm)

/-- The export numbers the five new darts in boundary order. Subdivide the
first of their edges and identify the result with the marked catalogue graph.
The initial five-star and bivalent neighbour are unique in the catalogue. -/
private def storedSourceChart (raw displayed : Graph) (occ : LabelMap)
    (iso : DartVertexMap) : Check (SourceChart × Signs) := do
  let [site] := raw.vertices.filter (fun v => (raw.star v).length == 5) | throw "missing five-star"
  let rawLegs := raw.star site
  ensure (rawLegs == [57,58,59,60,61]) "unexpected exporter boundary convention"
  let first := rawLegs.head!
  let ext ← get raw.partner first
  let x := raw.darts.length
  let w := raw.vertices.length
  let subdiv := Graph.mk (raw.darts ++ [x,x+1]) (raw.vertices ++ [w])
    (raw.inc ++ [(x,w),(x+1,w)])
    (raw.partner.map (fun (d,e) => (d, if d == first then x else if d == ext then x+1 else e))
      ++ [(x,first),(x+1,ext)])
  subdiv.validate
  let _ ← simpleIso subdiv displayed [] []
  let kept := iso.dartMap.toList
  let keptV := iso.vertexMap.toList
  let outside := raw.darts.filter (!rawLegs.contains ·)
  let canonicalLegs ← (List.range 5).mapM (get occ)
  checkBijection occ (List.range 5) canonicalLegs
  let dm := canonicalLegs.zip rawLegs ++ kept
  checkBijection dm raw.darts raw.darts
  checkBijection kept (raw.darts.filter (!canonicalLegs.contains ·)) outside
  let [v] := raw.vertices.filter (!(domain keptV).contains ·) | throw "ambiguous canonical five-star"
  let vm := (v,site)::keptV
  checkBijection vm raw.vertices raw.vertices
  let inv := fun (m : LabelMap) => m.map Prod.swap
  let incidence ← raw.darts.mapM fun d => do return (d,← get (inv vm) (← get raw.inc (← get dm d)))
  let partner ← raw.darts.mapM fun d => do return (d,← get (inv dm) (← get raw.partner (← get dm d)))
  let g := Graph.mk raw.darts raw.vertices incidence partner
  g.validate
  checkIso g raw dm vm
  let s ← orient g (canonicalLegs.map (fun d => (d, d != canonicalLegs.head!))) (some v)
  let moved ← dm.mapM fun (d,e) => do return (e,← signAt s d)
  return (⟨g,dm,vm,s⟩,← orient raw moved (some site))

/-- Verify a complete stored V2 trace, binding its initial graph and marked
edge to an independently supplied catalogue key. Reject truncated reductions. -/
def storedReplay (j : Lean.Json) (key : String) : Check (State × String) := do
  ensure ((← asString (← getObjVal j "format")) == "source_reduction_certificate" &&
    (← asNat (← getObjVal j "version")) == 2 && (← asString (← getObjVal j "source_key")) == key)
    "wrong V2 format, version or source"
  let initial ← decodeLinearCombination (← getObjVal j "initial")
  let [t] := initial.terms.toList | throw "expected one source"
  ensure ((← StepChecker.parseCoeff t.coefficient) == [1]) "wrong initial coefficient"
  let raw ← Graph.closed t.graph
  let steps ← asArray (← getObjVal j "steps")
  let some first := steps[0]? | throw "missing fundamental expansion"
  let st ← decodeStep first
  let some rc := st.replacementCertificates[0]? | throw "missing first branch"
  let (chart,signs) ← storedSourceChart raw (← displayedSource key)
    st.occurrence.dartMap.toList rc.complementIsomorphism
  let mut state := [Contribution.mk raw signs [1]]
  let mut count := 0
  for (entry,i) in steps.toList.zipIdx do
    let result ← (do replayStep state (← decodeStep entry) (if i == 0 then some chart else none)).mapError
      (fun e => s!"step {i}: {e}")
    state := result.state
    count := count + result.outputs.length
  for u in state do
    ensure ((← reduction u.graph).isNone) "trace ends with a reducible term"
  return (state,s!"{steps.size} stored combinations and {count} replacement branches checked")

def compareTop (left right : State) : Check (List String) := do
  let [d] := left.filter (fun t => t.graph.vertices.length == 22) | throw "expected one 0253 top term"
  ensure (Polynomial.beq d.coeff [2]) "0253 top coefficient differs from 2"
  let mut c : Poly := []
  for t in right do
    if t.graph == d.graph then
      for dart in d.graph.darts do
        ensure ((← signAt t.signs dart) == (← signAt d.signs dart)) "different orientations in identical labels"
    let _ ← orientedIso t d
    c := normalize (add c t.coeff)
  ensure (Polynomial.beq c [1]) "0254 top coefficient differs from 1"
  let residual := normalize (add c (smul ((-1 : Rat)/2) d.coeff))
  ensure residual.isEmpty "nonzero oriented residual"
  let sources ← d.graph.vertices.filterM fun v => signAt d.signs (d.graph.star v).head!
  return [s!"0253: coefficient {d.coeff}; sources {sources} in V2 labels",
    s!"0254: coefficient {c}; orientation-preserving bijection checked on {d.graph.vertices.length} vertices and {d.graph.darts.length} darts",
    "PASS: 0254 - (1/2) * 0253 has zero 22-vertex part before forgetting orientations"]

end E6Replay

def main (args : List String) : IO UInt32 := do
  let (path, other) ← match args with
    | [p] => pure (p, none)
    | [p,q] => pure (p, some q)
    | _ => IO.eprintln "usage: e6_cancel sources_0253.json [sources_0254.json]"; return 2
  let input ← IO.FS.readFile path
  let stored ← other.mapM IO.FS.readFile
  let result := do
    let (left,msg) ← E6Replay.replay0253 (← Lean.Json.parse input) none
    let direct ← E6Replay.reduce0254
    let checks ← E6Replay.compareTop left direct.top
    let mut log := [msg.getLast!,s!"0254 independent reduction: {direct.branches} RHS branches, {direct.leaves} irreducible leaves"] ++ checks
    if let some trace := stored then
      let (state,report) ← E6Replay.storedReplay (← Lean.Json.parse trace) E6Replay.source0254Key
      let checks ← E6Replay.compareTop left (state.filter (fun t => t.graph.vertices.length == 22))
      log := log ++ [s!"0254 V2: {report}"] ++ checks
    return log
  match result with
  | .error e => IO.eprintln s!"FAIL: {e}"; return 1
  | .ok lines => for l in lines do IO.println l
                 return 0
