import Certificates.StepChecker

/-! Finite labelled graphs for the E₆ V2 prefix checker. Raw labels can be sparse.
All maps from the certificate are checked on their full domains before use. -/
namespace E6Replay

abbrev Check := Except String
def ensure (p : Bool) (message : String) : Check Unit :=
  unless p do throw message

abbrev Labels := List Nat
abbrev LabelMap := List (Nat × Nat)
def domain (m : LabelMap) := m.map Prod.fst
def values (m : LabelMap) := m.map Prod.snd
def sameLabels (a b : Labels) := a.mergeSort == b.mergeSort
def get (m : LabelMap) (k : Nat) : Check Nat :=
  (m.lookup k).elim (.error s!"missing map entry at {k}") .ok

def checkDomain (m : LabelMap) (keys : Labels) : Check Unit :=
  ensure (sameLabels (domain m) keys && keys.Nodup) "map domain or duplicate key"

def checkInjection (m : LabelMap) (keys allowed : Labels) : Check Unit := do
  checkDomain m keys
  ensure ((values m).Nodup && (values m).all allowed.contains) "map is not an injection into target"

def checkBijection (m : LabelMap) (keys targets : Labels) : Check Unit := do
  checkDomain m keys
  ensure (sameLabels (values m) targets && targets.Nodup) "map is not a bijection onto target"

structure Graph where
  darts : Labels
  vertices : Labels
  inc : LabelMap
  partner : LabelMap
  deriving DecidableEq, Inhabited

def Graph.star (g : Graph) (v : Nat) : Labels :=
  (g.inc.filter (fun p => p.2 == v)).map Prod.fst

def Graph.validate (g : Graph) : Check Unit := do
  checkDomain g.inc g.darts
  checkBijection g.partner g.darts g.darts
  ensure (g.vertices.Nodup && (values g.inc).all g.vertices.contains) "bad incidence"
  for (d,e) in g.partner do
    ensure (d != e && (← get g.partner e) == d) "partners must be a fixed-point-free involution"

def Graph.closed (r : RawClosedGraph) : Check Graph := do
  let ds := r.darts.toList
  ensure (ds == List.range ds.length && r.vertices.toList == List.range r.vertices.size &&
    ds.length == r.vertexOf.size && ds.length == r.partner.size) "bad dense V2 graph"
  let g := Graph.mk ds r.vertices.toList (ds.zip r.vertexOf.toList) (ds.zip r.partner.toList)
  g.validate
  return g

def Graph.raw (r : RawDartGraph) : Check Graph := do
  let g := Graph.mk r.darts.toList r.vertices.toList r.vertexOf.toList r.partner.toList
  g.validate
  return g

def checkIso (g h : Graph) (dm vm : LabelMap) : Check Unit := do
  checkBijection dm g.darts h.darts
  checkBijection vm g.vertices h.vertices
  for (d,e) in dm do
    ensure ((← get vm (← get g.inc d)) == (← get h.inc e)) "isomorphism changes incidence"
    ensure ((← get dm (← get g.partner d)) == (← get h.partner e)) "isomorphism changes partners"

structure Normalisation where
  graph : Graph
  loops : Nat

/-- Splice an ordinary bivalent vertex. Removing a detached circle contributes
one loop factor. The relabelling must subsequently cover exactly the survivors. -/
def normalise (raw : Graph) : Check Normalisation := do
  let mut g := raw
  let mut loops := 0
  for v in raw.vertices do
    match g.star v with
    | [a,b] =>
      let x ← get g.partner a
      let y ← get g.partner b
      let survives := fun d => d != a && d != b
      let mut p := g.partner.filter (fun e => survives e.1)
      if x == b then
        ensure (y == a) "one-sided detached circle"
        loops := loops + 1
      else
        ensure (survives x && survives y && x != y) "invalid bivalent splice"
        p := p.map (fun e => if e.1 == x then (x,y) else if e.1 == y then (y,x) else e)
      g := ⟨g.darts.filter survives, g.vertices.erase v, g.inc.filter (fun e => survives e.1), p⟩
    | [_,_,_] => pure ()
    | _ => throw s!"invalid RHS valence at {v}"
  g.validate
  return ⟨g,loops⟩

/-- Colour 1 is outgoing from the incident vertex. An edge changes sign,
a trivalent star has constant sign, and a bivalent strand changes sign. -/
abbrev Signs := List (Nat × Bool)
def signAt (s : Signs) (d : Nat) : Check Bool :=
  (s.lookup d).elim (.error s!"missing orientation at dart {d}") .ok

def orient (g : Graph) (seeds : Signs) (site : Option Nat := none) : Check Signs := do
  let mut signs : Signs := []
  let mut todo := seeds
  -- Every fresh dart enqueues at most its partner and the three darts of its star.
  for _ in List.range (seeds.length + 4 * g.darts.length + 1) do
    match todo with
    | [] => break
    | (d,b)::rest =>
      todo := rest
      if let some old := signs.lookup d then
        ensure (old == b) s!"conflicting orientation at dart {d}"
      else
        signs := (d,b)::signs
        todo := ((← get g.partner d),!b)::todo
        let v ← get g.inc d
        let ds := g.star v
        if some v == site then
          ensure (ds.length == 5) "marked source must be five-valent"
        else
          match ds with
          | [a,c] => todo := ((if d == a then c else a),!b)::todo
          | [_,_,_] => todo := ds.map (fun e => (e,b)) ++ todo
          | _ => throw "invalid valence for an orientation"
  ensure (todo.isEmpty && signs.length == g.darts.length) "inconsistent or undetermined orientation"
  g.darts.mapM fun d => return (d, ← signAt signs d)

end E6Replay
