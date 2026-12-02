import Certificates.E6Prefix

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: lake exe e6_prefix <sources_0253.json>"; return 2
  let input ← IO.FS.readFile path
  match Lean.Json.parse input >>= E6Replay.runReplay with
  | .error e => IO.eprintln s!"FAIL: {e}"; return 1
  | .ok messages => for line in messages do IO.println line
                    return 0
