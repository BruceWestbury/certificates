import Certificates.E6Cancellation

open E6Replay

namespace E6Replay.Ordinary.Tests

private def closedSockets : Square.Context := ⟨[],[(0,1),(1,0)],0,true⟩
#guard closedSockets.validFor 2
#guard (bigonRhs closedSockets [1]) == ([0,6,2], ⟨[],[]⟩)

/-- Perturb every output for one bigon, and recollect the perturbed result.
Rejection must come from the local branch and not the later collection check. -/
private def rejectChange (s : State) (st : Step) (r : StepResult)
    (change : Contribution → Contribution) : Check Unit := do
  let outputs := r.outputs.map (List.map change)
  let others := s.filter (fun t => !(t.graph == r.host))
  let forged := {r with outputs, state := outputs.flatten.foldl insertTerm others}
  match Square.certifyBigonStep s st forged with
  | .ok _ => throw "accepted a corrupted bigon"
  | .error msg => ensure (msg == "branch coefficient, wiring or dart orientation differs") msg

def controls (j : Lean.Json) : Check String := do
  let (s,_) ← replay0253 j (some 5)
  let steps ← asArray (← getObjVal j "steps")
  let st ← decodeStep steps[5]!
  let r ← replayStep s st none
  ensure (r.outputs.length == 1 && r.outputs.flatten.all (fun t => !t.signs.isEmpty))
    "expected through-strand bigon at step 5"
  rejectChange s st r (fun t => {t with signs := t.signs.map (fun (d,b) => (d,!b))})
  let closed ← decodeStep steps[6]!
  let out ← replayStep r.state closed none
  ensure (out.outputs.length == 1 && out.outputs.flatten.all
    (fun t => t.graph.darts.isEmpty && t.coeff.head? == some 0)) "expected isolated circle at step 6"
  rejectChange r.state closed out (fun t => {t with coeff := t.coeff.drop 1})
  let (reference,_) ← replay0253 j none
  let (generic,report) ← storedReplay j source0253Key
  ensure (reference == generic) "the two 0253 replays produced different states"
  return report

end E6Replay.Ordinary.Tests

def main (args : List String) : IO UInt32 := do
  let [p] := args | IO.eprintln "expected the 0253 V2 trace"; return 2
  match Lean.Json.parse (← IO.FS.readFile p) >>= Ordinary.Tests.controls with
  | .error e => IO.eprintln e; return 1
  | .ok report =>
    IO.println s!"PASS: reversed exterior at step 5 and missing loop factor at step 6 rejected; generic 0253 replay: {report}"
    return 0
