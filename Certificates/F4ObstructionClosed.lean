import Certificates.F4Obstruction

namespace F4

/-- Acceptance supplies the derivation whose type is checked in the kernel. -/
private theorem checked {P : Prop} {r : Check {_lines : List String // P}}
    (ok : r.isOk = true) : P := by
  cases r with
  | ok out => exact out.property
  | error e => contradiction

private theorem rawAccepted : certificate.isOk = true := by native_decide
private theorem monicAccepted : monicCertificate.isOk = true := by native_decide

theorem raw_derivation : Derives [] [(witnessScalar,[])] := checked rawAccepted
theorem monic_derivation : Derives [] [(monicObstruction,[])] := checked monicAccepted

/-- The monic polynomial times the empty diagram is zero in the presented
unoriented F₄ quotient. The coefficient ring is represented by rational lists. -/
theorem scalarObstruction :
    (Quot.mk _ [(monicObstruction,([] : G))] : Quot Derives) = Quot.mk _ [] :=
  (Quot.sound monic_derivation).symm

end F4
