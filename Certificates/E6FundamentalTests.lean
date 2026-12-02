import Certificates.E6Cancellation

open E6Replay

namespace E6Replay.Fundamental.Tests

private def reverseSigns (s : Signs) : Signs := s.map (fun (d,b) => (d,!b))
private def reverseTerm (t : Contribution) : Contribution := {t with signs := reverseSigns t.signs}

private def recollect (r : StepResult) (outputs : List State) : StepResult :=
  {r with outputs, state := outputs.flatten.foldl insertTerm []}

private def mustReject (s : State) (ch : SourceChart) (st : Step) (r : StepResult)
    (message : String) : Check Unit := do
  compareForgotten r.state st.after
  match certifyStep s ch st r with
  | .ok _ => throw "accepted a corrupted initial expansion"
  | .error e => ensure (e.startsWith message) s!"unexpected diagnostic: {e}"

def checkSource (j : Lean.Json) (key : String) : Check Unit := do
  let src ← prepareStoredSource j key
  let t := src.initial
  let st := src.first
  let r ← replayStep [t] st (some src.chart)
  -- The two first trees have the same forgotten output on both actual sources.
  let a::b::rest := r.outputs | throw "missing tree branches"
  let [u] := a | throw "invalid first tree"
  let [v] := b | throw "invalid second tree"
  ensure (u.graph == v.graph && u.coeff == v.coeff) "fixture has unequal collected tree outputs"
  let some first := st.replacementCertificates[0]? | throw "missing first branch witness"
  let duplicate := {st with replacementCertificates := st.replacementCertificates.set! 1 first}
  mustReject [t] src.chart duplicate (recollect r (a::a::rest)) "no matching set of branches"
  -- Reversing even the source and all branch outputs cannot change the defining orientation.
  let reversed := reverseTerm t
  let revChart := {src.chart with signs := reverseSigns src.chart.signs}
  let rev := recollect {r with inputs := [reversed]} (r.outputs.map (List.map reverseTerm))
  mustReject [reversed] revChart st rev "invalid oriented five-socket complement"
  -- Moving the distinguished position alone preserves the forgotten linear combination too.
  let moved := st.occurrence.dartMap.map (fun (i,d) => (if i == 0 then 1 else if i == 1 then 0 else i,d))
  let changed := {st with occurrence := {st.occurrence with dartMap := moved}}
  mustReject [t] src.chart changed r "wrong ordered source darts"

end E6Replay.Fundamental.Tests

def main (args : List String) : IO UInt32 := do
  let [a,b] := args | IO.eprintln "expected the original 0253 and 0254 files"; return 2
  for (p,key) in [(a,source0253Key),(b,source0254Key)] do
    match Lean.Json.parse (← IO.FS.readFile p) >>= (Fundamental.Tests.checkSource · key) with
    | .error e => IO.eprintln e; return 1
    | .ok () => IO.println s!"PASS {p}: duplicate tree, global reversal and moved incoming socket rejected"
  return 0
