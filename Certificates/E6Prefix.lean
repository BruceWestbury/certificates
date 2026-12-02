import Certificates.E6Source0253
import Certificates.E6Substitution
import Lean.Data.Json.Parser

/-! Executable replay of the complete 0253 trace. States use the V2 labelled
graphs, with one exact coefficient per dart orientation. Geometry is shared
between contributions; each one's boundary signs are checked separately. -/
namespace E6Replay
open Polynomial

structure Contribution where
  graph : Graph
  signs : Signs
  coeff : Poly
  deriving Inhabited

abbrev State := List Contribution

def insertTerm (s : State) (t : Contribution) : State :=
  if t.coeff.isEmpty then s else
  match s with
  | [] => [t]
  | h::rest =>
    if h.graph == t.graph && h.signs == t.signs then
      let c := normalize (add h.coeff t.coeff)
      if c.isEmpty then rest else { h with coeff := c }::rest
    else h :: insertTerm rest t

def total (s : State) : Poly := normalize (s.foldl (fun c t => add c t.coeff) [])

def compareForgotten (s : State) (stored : LinearCombination) : Check Unit := do
  let actual := s.foldl (fun a t => insertTerm a { t with signs := [] }) []
  let mut expected := []
  for t in stored.terms do
    expected := insertTerm expected ⟨← Graph.closed t.graph,[],← StepChecker.parseCoeff t.coefficient⟩
  ensure (actual.length == expected.length && actual.all (fun t => expected.any
    (fun u => t.graph == u.graph && Polynomial.beq t.coeff u.coeff)))
    "forgetting orientations does not give the stored combination"

structure CheckedBranch where
  index : Nat
  geometry : Geometry

def resolveBranch (g : Graph) (cut : Cut) (r : ReplacementCertificate)
    (rule : LocalRule) : Check CheckedBranch := do
  let mut candidates := []
  let mut errors := []
  for (pat,i) in rule.rhs.zipIdx do
    match checkGeometry g cut r pat with
    | .ok b => candidates := ⟨i,b⟩::candidates
    | .error e => errors := s!"RHS {i}: {e}"::errors
  match candidates with
  | [b] => return b
  | [] => throw (String.intercalate "; " errors.reverse)
  | _ => throw "ambiguous ordered RHS"

structure StepResult where
  state : State
  host : Graph
  inputs : State
  outputs : List State  -- one list per recorded RHS, before collection

def replayStep (s : State) (st : Step) (first : Option SourceChart) : Check StepResult := do
  let rule ← LocalRule.decode st.rule
  ensure ((rule == .fundamental) == first.isSome) "unexpected fundamental expansion"
  let some rc0 := st.replacementCertificates[0]? | throw "missing replacement witnesses"
  let host ← Graph.closed rc0.beforeGraph
  let (inputs,others) := s.partition (fun t => t.graph == host)
  ensure (!inputs.isEmpty) "selected graph absent"
  let m := st.occurrence.dartMap.toList
  let source := first.elim host SourceChart.graph
  let cut ← checkOccurrence source m rule
  let mut seen := []
  let mut outputs := []
  let mut next := others
  for (r,i) in st.replacementCertificates.toList.zipIdx do
    let checked : Check (Nat × State) := do
      ensure ((← Graph.closed r.beforeGraph) == host &&
        r.beforeOccurrence.dartMap == st.occurrence.dartMap) "inconsistent selected occurrence"
      if let some chart := first then
        -- The raw expansion keeps the old context labels. Its isomorphism
        -- must agree with the independently validated source chart on them.
        for (a,b) in r.complementIsomorphism.dartMap do
          ensure ((← get chart.dartMap a) == b) "first-step context dart label"
        for (a,b) in r.complementIsomorphism.vertexMap do
          ensure ((← get chart.vertexMap a) == b) "first-step context vertex label"
      let b ← resolveBranch source cut r rule
      let terms ← inputs.mapM fun t => do
        let signs := first.elim t.signs SourceChart.signs
        let moved ← b.geometry.transport signs
        return Contribution.mk b.geometry.result moved (normalize (mul t.coeff b.geometry.factor))
      ensure (Polynomial.beq (total terms) (← StepChecker.parseCoeff r.coefficient))
        "recorded coefficient differs from oriented inputs times rule and loop factors"
      return (b.index,terms)
    let (idx,terms) ← checked.mapError (fun e => s!"branch {i}: {e}")
    seen := idx::seen
    outputs := terms::outputs
    next := terms.foldl insertTerm next
  ensure (sameLabels seen (List.range rule.rhs.length)) "missing or repeated RHS"
  compareForgotten next st.after
  return ⟨next,host,inputs,outputs.reverse⟩

private def expected193 : Poly := [-3888,-2592,-432]

private def sources (t : Contribution) : Check Labels := do
  t.graph.vertices.filterM fun v => do signAt t.signs (t.graph.star v).head!

/-- A pair of distinct vertices with equal neighbour multisets distinguishes
the two colour classes of this particular 12-vertex graph. -/
private def twinCount (g : Graph) (vs : Labels) : Check Nat := do
  let rows ← vs.mapM fun v => do
    let ns ← (g.star v).mapM fun d => do get g.inc (← get g.partner d)
    return (v,ns.mergeSort)
  return (rows.flatMap (fun (v,ns) => rows.filter (fun (w,ms) => v < w && ns == ms))).length

private def regression193 (r : StepResult) : Check Graph := do
  -- Inspect only graphs produced here; then inspect their fully collected coefficients.
  let candidates := (r.outputs.flatten.map Contribution.graph).eraseDups
  let mut witnesses := []
  for g in candidates do
    if g.vertices.length != 12 then continue
    let ts := r.state.filter (fun t => t.graph == g)
    if let [a,b] := ts then
      if a.coeff == expected193 && b.coeff == expected193 &&
          a.signs.map (fun (d,x) => (d,!x)) == b.signs then
        let na ← twinCount g (← sources a)
        let nb ← twinCount g (← sources b)
        if na != nb then witnesses := g::witnesses
  match witnesses with
  | [g] => return g
  | _ => throw "expected two inequivalent opposite orientations, each -432(n+3)^2"

private def regression222 (st : Step) (r : StepResult) (marked : Graph) : Check Unit := do
  ensure ((← LocalRule.decode st.rule) == .square && r.host == marked) "wrong marked square host"
  ensure (r.inputs.length == 2 && r.inputs.all (fun t => t.coeff == expected193) &&
    r.inputs[0]!.signs.map (fun (d,x) => (d,!x)) == r.inputs[1]!.signs) "both marked inputs required"
  ensure (r.outputs.length == 3) "three square branches required"
  let mut sizes := []
  for ts in r.outputs do
    let [a,b] := ts | throw "each branch must reduce both orientations"
    let size := a.graph.vertices.length
    sizes := size::sizes
    let factor : Poly := if size == 10 then [3,-1] else [18,6]
    ensure (a.graph == b.graph && a.signs.map (fun (d,x) => (d,!x)) == b.signs &&
      Polynomial.beq a.coeff (mul expected193 factor) && b.coeff == a.coeff)
      "unexpected oriented square output"
  ensure (sameLabels sizes [10,8,8]) "wrong sizes after the square"

private def replay (j : Lean.Json) (limit : Option Nat) : Check (List String) := do
  ensure ((← asString (← getObjVal j "format")) == "source_reduction_certificate" &&
    (← asNat (← getObjVal j "version")) == 2 &&
    (← asString (← getObjVal j "source_key")) == source0253Key) "expected E6 V2 source 0253"
  let initial ← decodeLinearCombination (← getObjVal j "initial")
  let [term] := initial.terms.toList | throw "expected one initial graph"
  ensure ((← StepChecker.parseCoeff term.coefficient) == [1]) "initial coefficient must be one"
  let raw ← Graph.closed term.graph
  let steps ← asArray (← getObjVal j "steps")
  ensure (steps.size >= 223) "trace ends before step 222"
  let first ← decodeStep steps[0]!
  let some rc := first.replacementCertificates[0]? | throw "missing initial branch"
  let chart ← sourceChart raw first.occurrence.dartMap.toList rc.complementIsomorphism
  let initialSigns ← chart.dartMap.mapM fun (d,e) => return (e,← signAt chart.signs d)
  let mut state := [Contribution.mk raw (← orient raw initialSigns (some 19)) [1]]
  let mut marked : Option Graph := none
  let mut count := 0
  let distinguished ← get first.occurrence.dartMap.toList 0
  let rawLeg ← get chart.dartMap distinguished
  let mut messages := [s!"source 0253: distinguished incoming leg {distinguished} -> {rawLeg}, raw partner {← get raw.partner rawLeg}"]
  let stepCount := limit.getD steps.size
  for i in List.range stepCount do
    let st ← (decodeStep steps[i]!).mapError (fun e => s!"step {i}: {e}")
    let r ← (replayStep state st (if i == 0 then some chart else none)).mapError
      (fun e => s!"step {i}: {e}")
    state := r.state
    count := count + r.outputs.length
    if i == 193 then
      let graph ← regression193 r
      marked := some graph
      for t in state.filter (fun t => t.graph == graph) do
        messages := messages ++ [s!"step 193: sources {← sources t}, coefficient {t.coeff}"]
    if i == 222 then
      let some g := marked | throw "missing step 193 witness"
      regression222 st r g
      messages := messages ++ [s!"step 222: square checked on {r.inputs.length} marked orientations"]
      for (terms,idx) in r.outputs.zipIdx do
        let c := terms.map Contribution.coeff
        messages := messages ++ [s!"  branch {idx}: {terms.head!.graph.vertices.length} vertices, coefficients {c}"]
  return messages ++ [s!"PASS: {stepCount} stored combinations and {count} replacement branches checked"]

/-- Replay the original regression prefix through zero-based step 222. -/
def runPrefix (j : Lean.Json) := replay j (some 223)

/-- Replay every recorded step of source 0253. -/
def runReplay (j : Lean.Json) := replay j none

end E6Replay

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: lake exe e6_prefix <sources_0253.json>"; return 2
  let input ← IO.FS.readFile path
  match Lean.Json.parse input >>= E6Replay.runReplay with
  | .error e => IO.eprintln s!"FAIL: {e}"; return 1
  | .ok messages => for line in messages do IO.println line
                    return 0
