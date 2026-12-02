import Certificates.E6SquareCheck

namespace E6Replay.Direct
open Square Polynomial

/-- Verify the direct constructor's coefficient and signed dart renaming
against an independently specified semantic filling. -/
private def fitted (p : Poly × Net) (t : Contribution) (rename : Nat → Nat) :
    Check (PLift (Square.Derives [p] [term t])) := do
  if hc : p.1 = t.coeff then
    if hg : p.2.Renames (diagram t) rename then
      return ⟨by simpa [term,←hc] using Square.Derives.rename p.1 hg⟩
  throw "direct filling differs in coefficient or oriented wiring"

def ordinary (t : Contribution) (cut : Cut) (rule : LocalRule) : (outputs : State) →
    Check (PLift (Ordinary.Derives [term t] (expr outputs)))
  | [u] => do
    ensure (rule == .bigon) "expected bigon"
    let (c,back) ← cutContext 2 t cut.occurrence
    if hv : c.validFor 2 = true then
      if hg : (c.polygon 2).Renames (diagram t) (fun d => (back.lookup d).getD d) then
        let out ← fitted (Ordinary.bigonRhs c t.coeff) u id
        return ⟨(Ordinary.Derives.ofSquare (Derives.rename t.coeff hg).symm).trans
          ((Ordinary.Derives.bigon c t.coeff hv).trans (.ofSquare out.down))⟩
    throw "direct bigon does not reconstruct the oriented host"
  | [a,b,d] => do
    ensure (rule == .square) "expected square"
    let (c,back) ← cutContext 4 t cut.occurrence
    if hv : c.valid = true then
      if hg : c.square.Renames (diagram t) (fun x => (back.lookup x).getD x) then
        let h ← fitted (normalize (mul t.coeff [3,-1]),c.tree) a id
        let u ← fitted (smoothTerm t.coeff (c.smoothing 0 1 2 3)) b id
        let v ← fitted (smoothTerm t.coeff (c.smoothing 0 3 1 2)) d id
        return ⟨.ofSquare ((Derives.rename t.coeff hg).symm.trans
          ((Derives.square c t.coeff hv).trans (h.down.append (u.down.append v.down))))⟩
    throw "direct square does not reconstruct the oriented host"
  | _ => throw "wrong number of direct ordinary outputs"

private def initialFillings (c : Context) (w : Poly) :
    (fs : List Fundamental.Filling) → (ts : State) →
    Check (PLift (Derives (fs.map (Fundamental.fillingTerm c w)) (expr ts)))
  | [],[] => pure ⟨.refl _⟩
  | f::fs,t::ts => do
    let rename := fun d => if d < c.base then d else c.base +
      (((Fundamental.patternLabels f).lookup (d-c.base)).getD 9)
    let h ← fitted (Fundamental.fillingTerm c w f) t rename
    let rest ← initialFillings c w fs ts
    return ⟨h.down.append rest.down⟩
  | _,_ => throw "wrong number of direct fundamental outputs"

def initial (t : Contribution) (cut : Cut) (outputs : State) :
    Check (PLift (Fundamental.Derives [] (expr outputs))) := do
  let base := t.graph.darts.foldl max 0 + 1
  let localToHost := ((List.range 5).map (base+·)).zip cut.boundary
  let hostToLocal := localToHost.map Prod.swap
  let toLocal := fun d => (hostToLocal.lookup d).getD d
  let stars := cut.keptVertices.map
    (fun v => (t.graph.star v).map (fun d => (d,t.signs.lookup d)))
  let wires := t.graph.partner.map (fun (a,b) => (toLocal a,toLocal b))
  let c := Context.mk stars wires base false
  if hv : Fundamental.valid c = true then
    if _host : (Fundamental.marked c).Renames (diagram t) (fun d => (localToHost.lookup d).getD d) then
      let h ← initialFillings c t.coeff Fundamental.fillings outputs
      return ⟨(Fundamental.Derives.seven c t.coeff hv).trans (.ordinary (.ofSquare h.down))⟩
  throw "direct source does not reconstruct the marked five-star"

end E6Replay.Direct
