import Certificates.E6OrientedCollection

namespace E6Replay
open Polynomial

/-- Contract the endpoints of a length-two path in the cubic parent. Drop
one of the two resulting parallel edges at the middle vertex, so its remaining
edge to the five-star marks position zero. -/
private def contractInterval (parent : Graph) (a b c : Nat) : Check Graph := do
  ensure ([a,b,c].Nodup && parent.vertices.all (fun v => (parent.star v).length == 3))
    "expected three distinct vertices in a cubic parent"
  let edge := fun x y => (parent.star x).filterM (fun d => do
    return (← get parent.inc (← get parent.partner d)) == y)
  let [_] ← edge b a | throw "missing first interval edge"
  let [d] ← edge b c | throw "missing second interval edge"
  let e ← get parent.partner d
  let kept := fun x => x != d && x != e
  let g := Graph.mk (parent.darts.filter kept) (parent.vertices.erase c)
    ((parent.inc.filter (fun p => kept p.1)).map (fun (i,v) => (i, if v == c then a else v)))
    (parent.partner.filter (fun p => kept p.1))
  g.validate
  return g

structure Auxiliary where
  name : String
  parent : String
  interval : Nat × Nat × Nat
  weight : Poly

/-- Catalogue graph6 labels, contraction intervals, and elimination weights
from the E6 block of obstruction-witness-traces.json, in descending degree. -/
private def auxiliaries : List Auxiliary := [
  ⟨"t20_007", "S???????F?R?`_SOGE?h?Gg?J??I_@O_?", (10,2,16), [-6,2]⟩,
  ⟨"t20_008", "S???????F?R?`_SOGE?h?HO?HO?T?@C_?", (10,0,12), [12,-2]⟩,
  ⟨"t18_002", "Q??????wCoOoSOPGD_?R?Cg?b??", (9,0,10), [72,-12]⟩,
  ⟨"t18_001", "Q??????wCoOoSOPGD_?R?Cg?b??", (9,0,11), [-144,48,-4]⟩,
  ⟨"t14_000", "M???FAW`agD_K_Q_?", (7,0,8), [4455/2,-3051,1008,-153,17/2]⟩ ]

/-- Coefficient of the empty diagram, stored as the product of its linear factors. -/
def obstructionScalar : Poly :=
  ([-3,-3,-1,0,0,1,3,3,6,9,15,27] : List Rat).foldl
    (fun p root => mul p [-root,1]) [144]

abbrev VanishingState := {s : State // Fundamental.Derives [] (Square.expr s)}

private def addCertifiedRow (s row : VanishingState) : Check VanishingState := do
  let result ← collectOriented s.val row.val
  have together : Fundamental.Derives [] (Square.expr (s.val ++ row.val)) := by
    simpa [Square.expr] using s.property.append row.property
  return ⟨result.val,together.trans (.ordinary (.ofSquare result.property))⟩

abbrev ScalarDerivation :=
  Fundamental.Derives [] [(obstructionScalar,(⟨[],[]⟩ : Square.Net))]

/-- Build the derivation directly from the seven fixed catalogue sources. If a
stored 0253 replay is supplied, cross-check its full weighted row as well. -/
private def certifySources (stored : Option (State × String)) :
    Check {_log : List String // ScalarDerivation} := do
  let r254 ← reduceSourceCertified (← displayedSource source0254Key) [1]
  let r253 ← reduceSourceCertified (← displayedSource source0253Key) [-1/2]
  let mut log := []
  if let some (s253,msg) := stored then
    let top ← compareTop s253 r254.val.top
    let againstStored := s253.map fun t => {t with coeff := normalize (mul [1/2] t.coeff)}
    let checked ← collectOriented [] (r253.val.terms ++ againstStored)
    ensure checked.val.isEmpty "weighted direct 0253 differs from the stored oriented row"
    log := [msg,top.getLast!]
  let empty : VanishingState := ⟨[],.ordinary (.ofSquare (.refl _))⟩
  let first ← addCertifiedRow empty ⟨r254.val.terms,r254.property⟩
  let mut s ← addCertifiedRow first ⟨r253.val.terms,r253.property⟩
  ensure (s.val.all (fun t => t.graph.vertices.length < 22)) "22-vertex residual"
  log := log ++ [s!"0254: {r254.val.branches} RHS branches, {r254.val.leaves} terminal leaves"]
  for row in auxiliaries do
    let (a,b,c) := row.interval
    let g ← contractInterval (← displayedSource row.parent) a b c
    let r ← reduceSourceCertified g row.weight
    s ← addCertifiedRow s ⟨r.val.terms,r.property⟩
    log := log ++ [s!"{row.name}: {r.val.branches} RHS branches, {r.val.leaves} terminal leaves; remaining orders {(s.val.map (fun t => t.graph.vertices.length)).eraseDups.mergeSort}"]
  if h : Square.expr s.val = [(obstructionScalar,⟨[],[]⟩)] then
    return ⟨log ++ [s!"PASS: only the empty diagram remains, coefficient {obstructionScalar}"],by simpa only [h] using s.property⟩
  throw s!"unexpected oriented residual {s.val.map (fun t => (t.graph.vertices.length, Polynomial.toString t.coeff))}"

/-- The file-free certificate used by the closed obstruction theorem. -/
def directObstructionCertificate := certifySources none

def obstructionCertificate (trace : Lean.Json) :
    Check {_log : List String // ScalarDerivation} := do
  let stored ← storedReplayCertified trace source0253Key
  certifySources (some stored.val)

def checkObstruction (trace : Lean.Json) : Check (List String) :=
  (obstructionCertificate trace).map Subtype.val

/-- Acceptance proves the specified scalar times the empty diagram vanishes
in the quotient by the oriented relations. -/
theorem checkObstruction_sound {trace log} (accepted : checkObstruction trace = .ok log) :
    (Quot.mk _ [(obstructionScalar,(⟨[],[]⟩ : Square.Net))] : Fundamental.Space) = Fundamental.zero := by
  cases h : obstructionCertificate trace with
  | error e => simp [checkObstruction,h,Except.map] at accepted
  | ok cert => exact (Quot.sound cert.property).symm

end E6Replay

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: e6_obstruction sources_0253.json"; return 2
  match Lean.Json.parse (← IO.FS.readFile path) >>= E6Replay.checkObstruction with
  | .error e => IO.eprintln s!"FAIL: {e}"; return 1
  | .ok lines => for line in lines do IO.println line
                 return 0
