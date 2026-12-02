import Certificates.E6Obstruction

namespace E6Replay

/-- The single native computation used by the closed theorem. All seven graph
keys, intervals and weights are fixed in the imported checker. -/
private theorem directObstruction_accepted : directObstructionCertificate.isOk = true := by
  native_decide

/-- Closed derivation of the scalar obstruction from the oriented local rules. -/
theorem scalarObstruction_derivation : ScalarDerivation := by
  cases h : directObstructionCertificate with
  | error e =>
    have failed : false = true := by simpa only [h] using directObstruction_accepted
    contradiction
  | ok cert => exact cert.property

/-- The scalar multiple of the empty diagram vanishes in the oriented quotient. -/
theorem scalarObstruction :
    (Quot.mk _ [(obstructionScalar,(⟨[],[]⟩ : Square.Net))] : Fundamental.Space) = Fundamental.zero :=
  (Quot.sound scalarObstruction_derivation).symm

private theorem obstructionCoefficients : obstructionScalar =
    [0,0,-255091680,97312752,299076624,-118272960,-44323200,22013856,
      184032,-1045440,154080,-8208,144] := by decide +kernel

/-- Evaluation of the coefficient list agrees with the factored obstruction. -/
theorem obstructionScalar_eval (n : Rat) :
    Polynomial.eval obstructionScalar n =
      144*n^2*(n+3)^2*(n+1)*(n-1)*(n-3)^2*(n-6)*(n-9)*(n-15)*(n-27) := by
  rw [obstructionCoefficients]
  change 0 + 0*n^0 + 0*n^1 + (-255091680)*n^2 + 97312752*n^3 + 299076624*n^4
    + (-118272960)*n^5 + (-44323200)*n^6 + 22013856*n^7 + 184032*n^8
    + (-1045440)*n^9 + 154080*n^10 + (-8208)*n^11 + 144*n^12 = _
  grind

/-- The roots of the scalar polynomial over the rationals. -/
theorem obstructionScalar_eval_zero_iff (n : Rat) :
    Polynomial.eval obstructionScalar n = 0 ↔
      n ∈ ([-3,-1,0,1,3,6,9,15,27] : List Rat) := by
  rw [obstructionScalar_eval]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  simp only [Rat.mul_eq_zero]
  grind

/-- A rational evaluation of the quotient sending zero to zero and evaluating
scalar multiples of the empty diagram at n forces n to be one of these roots. -/
theorem rationalParameter_mem (n : Rat) (value : Fundamental.Space → Rat)
    (zero : value Fundamental.zero = 0)
    (onEmpty : ∀ p : Polynomial.Poly,
      value (Quot.mk _ [(p,(⟨[],[]⟩ : Square.Net))]) = Polynomial.eval p n) :
    n ∈ ([-3,-1,0,1,3,6,9,15,27] : List Rat) := by
  apply (obstructionScalar_eval_zero_iff n).mp
  rw [← onEmpty, scalarObstruction, zero]

end E6Replay
