import Certificates.E6Cancellation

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

/-- Each merge requires a checked dart-sign-preserving isomorphism. An
unmatched term keeps its own coefficient until a later row cancels it. -/
private def collect (s : State) (t : Contribution) : State :=
  match s with
  | [] => if t.coeff.isEmpty then [] else [t]
  | u::rest =>
    if t.graph.vertices.length == u.graph.vertices.length && (orientedIso t u).isOk then
      let c := normalize (add t.coeff u.coeff)
      if c.isEmpty then rest else {u with coeff := c}::rest
    else u :: collect rest t

private def addRow (s terms : State) (weight : Poly) : State :=
  terms.foldl (fun acc t => collect acc {t with coeff := normalize (mul weight t.coeff)}) s

private def expectedScalar : Poly :=
  ([-3,-3,-1,0,0,1,3,3,6,9,15,27] : List Rat).foldl
    (fun p root => mul p [-root,1]) [144]

def checkObstruction (trace : Lean.Json) : Check (List String) := do
  let (s253,msg) ← replay0253 trace none
  for t in s253 do
    ensure ((← reduction t.graph).isNone) "0253 trace ends with a reducible term"
  let r254 ← reduceSource (← displayedSource source0254Key) (fun _ => true)
  let top ← compareTop s253 r254.top
  let mut s := addRow (addRow [] r254.terms [1]) s253 [-1/2]
  ensure (s.all (fun t => t.graph.vertices.length < 22)) "22-vertex residual"
  let mut log := [msg.getLast!, top.getLast!, s!"0254: {r254.branches} RHS branches, {r254.leaves} terminal leaves"]
  for row in auxiliaries do
    let (a,b,c) := row.interval
    let g ← contractInterval (← displayedSource row.parent) a b c
    let r ← reduceSource g (fun _ => true)
    s := addRow s r.terms row.weight
    log := log ++ [s!"{row.name}: {r.branches} RHS branches, {r.leaves} terminal leaves; remaining orders {(s.map (fun t => t.graph.vertices.length)).eraseDups.mergeSort}"]
  let [scalar] := s | throw s!"expected only the empty diagram; residual {s.map (fun (t : Contribution) => (t.graph.vertices.length, Polynomial.toString t.coeff))}"
  ensure (scalar.graph.vertices.isEmpty && scalar.graph.darts.isEmpty && scalar.signs.isEmpty)
    "residual diagram is nonempty"
  ensure (Polynomial.beq scalar.coeff expectedScalar) s!"unexpected scalar {scalar.coeff}"
  return log ++ [s!"PASS: only the empty diagram remains, coefficient {scalar.coeff}"]

end E6Replay

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: e6_obstruction sources_0253.json"; return 2
  match Lean.Json.parse (← IO.FS.readFile path) >>= E6Replay.checkObstruction with
  | .error e => IO.eprintln s!"FAIL: {e}"; return 1
  | .ok lines => for line in lines do IO.println line
                 return 0
