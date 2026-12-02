import Certificates.E6SquareCalculus

namespace E6Replay.Ordinary
open Square Polynomial

/-- Glue the through-strand into the two-socket complement. If the sockets
were already paired, the closure produces one circle in addition to 2(n+3). -/
def bigonRhs (c : Context) (w : Poly) : Poly × Net :=
  let (wires,loops) := splice c.wires c.base (c.base+1)
  (normalize (mul w (List.replicate loops 0 ++ [6,2])), ⟨c.exterior,wires⟩)

/-- Extend the square calculus by the local bigon relation. Keeping the
square calculus as a subpresentation preserves the stronger square-only theorem. -/
inductive Derives : Expr → Expr → Prop where
  | ofSquare : Square.Derives x y → Derives x y
  | bigon (c : Context) (w) : c.validFor 2 = true →
      Derives [(w,c.polygon 2)] [bigonRhs c w]
  | append : Derives x y → Derives z t → Derives (x ++ z) (y ++ t)
  | symm : Derives x y → Derives y x
  | trans : Derives x y → Derives y z → Derives x z

abbrev Space := Quot Derives
def denote (s : State) : Space := Quot.mk _ (expr s)
theorem denote_eq {s t : State} (h : Derives (expr s) (expr t)) : denote s = denote t :=
  Quot.sound h

end E6Replay.Ordinary
