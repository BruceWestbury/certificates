import Certificates.F4Obstruction

def main : IO UInt32 := do
  match F4.certificate, F4.monicCertificate with
  | .ok raw, .ok monic =>
    for msg in raw.val do IO.println msg
    IO.println monic.val.getLast!
    IO.println "PASS F4: n*(n-26)*(n-14)*(n-8)*(n-5)*(n-2)^2*(n+1)*(n+2)"
    return 0
  | .error e, _ | _, .error e => IO.eprintln e; return 1
