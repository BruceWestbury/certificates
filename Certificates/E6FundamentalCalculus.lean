import Certificates.E6BigonCalculus

/-! The defining relation is a sum of three trees minus six times the sum
of four diagrams consisting locally of a strand and a trivalent vertex.
Its closure is zero. The five-star marks the hole and is used only to
identify the source of the certificate. -/
namespace E6Replay.Fundamental
open Square Polynomial

/-- Socket 0 is incoming. Sockets 1 through 4 are outgoing. -/
def sockets (c : Context) : Star :=
  (List.range 5).map (fun i => (c.base+i,some (i != 0)))

def valid (c : Context) := c.validWith (sockets c)

def marked (c : Context) : Net := ⟨c.exterior ++ [sockets c], c.wires⟩

inductive Filling where
  | tree (a b d e : Nat)
  | strand (paired a b d : Nat)
  deriving Repr

/-- Pair partitions of the four outgoing sockets, followed by the four
choices of outgoing socket joined to socket zero. -/
def fillings : List Filling :=
  [.tree 1 2 3 4, .tree 1 3 2 4, .tree 1 4 2 3,
   .strand 1 2 3 4, .strand 2 1 3 4, .strand 3 1 2 4, .strand 4 1 2 3]

def fillingTerm (c : Context) (w : Poly) : Filling → Poly × Net
  | .tree a b d e =>
    let k := c.base
    (w, ⟨c.exterior ++ [star [k,k+5,k+7] false, star [k+a,k+b,k+6] true,
                          star [k+d,k+e,k+8] true],
         c.wires ++ edge (k+5) (k+6) ++ edge (k+7) (k+8)⟩)
  | .strand paired a b d =>
    let k := c.base
    let (wires,loops) := splice c.wires k (k+paired)
    (normalize (mul w (List.replicate loops 0 ++ [-6])),
      ⟨c.exterior ++ [star [k+a,k+b,k+d] true], wires⟩)

def relation (c : Context) (w : Poly) : Expr := fillings.map (fillingTerm c w)

/-- Presentation of the oriented quotient: the ordinary calculus and the
displayed five-socket relation in any valid oriented complement. -/
inductive Derives : Expr → Expr → Prop where
  | ordinary : Ordinary.Derives x y → Derives x y
  | seven (c : Context) (w : Poly) : valid c = true → Derives [] (relation c w)
  | append : Derives x y → Derives z u → Derives (x ++ z) (y ++ u)
  | symm : Derives x y → Derives y x
  | trans : Derives x y → Derives y z → Derives x z

abbrev Space := Quot Derives
def denote (s : State) : Space := Quot.mk _ (expr s)
def zero : Space := Quot.mk _ []
theorem vanishes {s : State} (h : Derives [] (expr s)) : denote s = zero :=
  (Quot.sound h).symm

end E6Replay.Fundamental
