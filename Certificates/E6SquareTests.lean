import Certificates.E6Prefix

open E6Replay

namespace E6Replay.Square.Tests

/-- All sockets are paired in the exterior. One smoothing closes two circles,
the other closes one. -/
private def paired : Context := ⟨[],[(0,1),(1,0),(2,3),(3,2)],0,true⟩
#guard paired.valid
example : (paired.smoothing 0 1 2 3).2 = 2 := by decide
example : (paired.smoothing 0 3 1 2).2 = 1 := by decide
#guard ((paired.rhs [1]).map Prod.fst) == [[3,-1],[0,0,18,6],[0,18,6]]

/-- Swapping two outputs with the same underlying graph and coefficient
leaves the entire collected state unchanged. It corrupts the assignment
of the two opposite orientations to their individual inputs at step 222. -/
def checkSwapped (j : Lean.Json) : Check Unit := do
  let (s,_) ← replay0253 j (some 222)
  let st ← decodeStep (← asArray (← getObjVal j "steps"))[222]!
  let r ← replayStep s st none
  let ([a,b]::rest) := r.outputs | throw "expected two oriented outputs on branch zero"
  ensure (a.graph == b.graph && a.coeff == b.coeff && a.signs != b.signs) "wrong test fixture"
  let swapped := {r with outputs := [b,a]::rest}
  match certifyStep s st swapped with
  | .ok _ => throw "accepted the swapped orientations"
  | .error msg => ensure (msg == "recorded branches do not realise the three ordered square fillings") msg

end E6Replay.Square.Tests

def main (args : List String) : IO UInt32 := do
  let [p] := args | IO.eprintln "usage: lake env lean --run Certificates/E6SquareTests.lean sources_0253.json"; return 2
  match Lean.Json.parse (← IO.FS.readFile p) >>= Square.Tests.checkSwapped with
  | .error e => IO.eprintln e; return 1
  | .ok () => IO.println "PASS: in step 222 the swapped branch orientations were rejected"; return 0
