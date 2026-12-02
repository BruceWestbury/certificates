import Certificates.E6Direct

open E6Replay

namespace E6Replay.Direct.Tests

/-- Exercise the semantic checks on proposed outputs before collection. -/
def check : Check Unit := do
  let (host,cut) ← initial0254
  let outputs ← LocalRule.fundamental.rhs.mapM (substitute host cut)
  let _ ← initial host cut outputs
  let a::b::rest := outputs | throw "missing fundamental branches"
  ensure ((initial host cut (a::a::rest)).isOk == false) "accepted a duplicated fundamental tree"
  let reversed := {b with signs := b.signs.map (fun (d,s) => (d,!s))}
  ensure ((initial host cut (a::reversed::rest)).isOk == false) "accepted a reversed tree"
  for t in outputs do
    if let some (rule,site) ← reduction t.graph then
      let branches ← rule.rhs.mapM (substitute t site)
      let _ ← ordinary t site rule branches
      let u::us := branches | throw "missing ordinary branch"
      let wrong := {u with coeff := Polynomial.add u.coeff [1]}
      ensure (!(ordinary t site rule (wrong::us)).isOk) "accepted a changed ordinary coefficient"
      ensure (!(ordinary t site rule us).isOk) "accepted an omitted ordinary branch"
      return ()
  throw "fixture has no reducible first filling"

end E6Replay.Direct.Tests

def main : IO UInt32 := do
  match Direct.Tests.check with
  | .error e => IO.eprintln e; return 1
  | .ok () =>
    IO.println "PASS: duplicated tree, reversed tree, changed coefficient and omitted branch rejected"
    return 0
