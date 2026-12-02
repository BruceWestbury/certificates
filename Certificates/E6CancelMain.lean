import Certificates.E6Cancellation

def main (args : List String) : IO UInt32 := do
  let (path, other) ← match args with
    | [p] => pure (p, none)
    | [p,q] => pure (p, some q)
    | _ => IO.eprintln "usage: e6_cancel sources_0253.json [sources_0254.json]"; return 2
  let input ← IO.FS.readFile path
  let stored ← other.mapM IO.FS.readFile
  let result := do
    let j253 ← Lean.Json.parse input
    let (left,msg) ← E6Replay.replay0253 j253 none
    let direct ← E6Replay.reduce0254
    let checks ← E6Replay.compareTop left direct.top
    let mut log := [msg.getLast!,s!"0254 independent reduction: {direct.branches} RHS branches, {direct.leaves} irreducible leaves"] ++ checks
    if let some trace := stored then
      let (checked253,report253) ← E6Replay.storedReplay j253 E6Replay.source0253Key
      E6Replay.ensure (checked253 == left) "0253 full replay disagrees with the regression replay"
      log := log ++ [s!"0253 oriented zero relation: {report253}"]
      let (state,report) ← E6Replay.storedReplay (← Lean.Json.parse trace) E6Replay.source0254Key
      let checks ← E6Replay.compareTop left (state.filter (fun t => t.graph.vertices.length == 22))
      log := log ++ [s!"0254 oriented zero relation: {report}"] ++ checks
    return log
  match result with
  | .error e => IO.eprintln s!"FAIL: {e}"; return 1
  | .ok lines => for l in lines do IO.println l
                 return 0
