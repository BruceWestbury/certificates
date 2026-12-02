import Certificates.E6Cancellation

namespace E6Replay

/-- Reuse a representative only after checking a signed renaming of its full
net. Keep the incoming coefficient when transporting the diagram. -/
private def representative (t : Contribution) :
    (s : State) → Check {u : Contribution // Square.Derives [Square.term t] [Square.term u]}
  | [] => pure ⟨t,.refl _⟩
  | u::us => do
    if t.graph.vertices.length == u.graph.vertices.length then
      if let .ok (dm,_) := orientedIso t u then
        if h : (Square.diagram t).Renames (Square.diagram u) (fun d => (dm.lookup d).getD d) then
          return ⟨{u with coeff := t.coeff},.rename t.coeff h⟩
        throw "proposed oriented isomorphism does not rename the signed net"
    representative t us

/-- Collect a list modulo oriented isomorphisms, certifying each coefficient
addition and each removal of a zero coefficient. -/
def collectOriented (s : State) :
    (ts : State) → Check {u : State // Square.Derives (Square.expr (s ++ ts)) (Square.expr u)}
  | [] => pure ⟨s,by simp only [List.append_nil]; exact .refl _⟩
  | t::ts => do
    let r ← representative t s
    let merged := insertTerm s r.val
    have one : Square.Derives (Square.expr (s ++ [t])) (Square.expr merged) := by
      have h := (Square.Derives.refl (Square.expr s)).append r.property
      exact (by simpa [Square.expr] using h : Square.Derives _ (Square.expr (s ++ [r.val]))).trans
        (Square.fold_sound s [r.val])
    let rest ← collectOriented merged ts
    have step := one.append (Square.Derives.refl (Square.expr ts))
    return ⟨rest.val,(by simpa [Square.expr,List.append_assoc] using step :
      Square.Derives _ (Square.expr (merged ++ ts))).trans rest.property⟩

end E6Replay
