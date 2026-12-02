import Certificates.E6ReplayCore

/-! A presentation of closed oriented diagrams with the local square relation.
The four sockets are ordered and may be wired to one another in the complement.
Trivalent vertices have unordered stars. Strands have no internal vertex, and
splicing a closed wire contributes n. No certificate or replay function occurs
in the relations of the presentation. -/
namespace E6Replay.Square
open Polynomial

abbrev Star := List (Nat × Option Bool)

structure Net where
  stars : List Star
  wires : LabelMap -- both directions of each edge
  deriving DecidableEq, Inhabited

def Net.names (g : Net) := g.stars.flatMap (List.map Prod.fst)
def Net.rename (g : Net) (f : Nat → Nat) : Net :=
  ⟨g.stars.map (List.map (fun (d,b) => (f d,b))), g.wires.map (fun (a,b) => (f a,f b))⟩
private def orderStar (s : Star) := s.mergeSort (fun a b => a.1 ≤ b.1)
def Net.Renames (g h : Net) (f : Nat → Nat) : Prop :=
  let labels := (g.names ++ domain g.wires ++ values g.wires).eraseDups
  let renamed := g.rename f
  (labels.map f).Nodup ∧ renamed.wires.Perm h.wires ∧
    (renamed.stars.map orderStar).Perm (h.stars.map orderStar)
instance (g h : Net) (f : Nat → Nat) : Decidable (g.Renames h f) := by
  unfold Net.Renames
  infer_instance

def diagram (t : Contribution) : Net :=
  ⟨t.graph.vertices.map (fun v => (t.graph.star v).map (fun d => (d,t.signs.lookup d))),
    t.graph.partner⟩
abbrev Expr := List (Poly × Net)
def term (t : Contribution) : Poly × Net := (t.coeff,diagram t)
def expr (s : State) : Expr := s.map term

structure Context where
  exterior : List Star
  wires : LabelMap
  base : Nat -- the four sockets and all local darts are fresh
  first : Bool

def Context.portSign (c : Context) (i : Nat) := if i%2 == 0 then c.first else !c.first
def Context.socketsFor (c : Context) (count : Nat) := (List.range count).map (fun i => (c.base+i, some (c.portSign i)))
def Context.sockets (c : Context) := c.socketsFor 4
def Context.validFor (c : Context) (count : Nat) : Bool := Id.run do
  let outside := c.exterior.flatten
  let ends := outside ++ c.socketsFor count
  return outside.all (fun d => d.1 < c.base) &&
    c.exterior.all (fun s => s.length == 3 && s.all (fun p => p.2.isSome && p.2 == s.head!.2)) &&
    (ends.map Prod.fst).Nodup && sameLabels (domain c.wires) (ends.map Prod.fst) &&
    c.wires.all (fun (x,y) => x != y && c.wires.lookup y == some x &&
      match ends.lookup x, ends.lookup y with
      | some (some u), some (some v) => u != v
      | _, _ => false)

def Context.valid (c : Context) := c.validFor 4

private def star (ds : Labels) (b : Bool) : Star := ds.map (fun d => (d,some b))
private def edge (a b : Nat) : LabelMap := [(a,b),(b,a)]

/-- At each polygon vertex the darts are its socket, its edge to the
next vertex, and its edge from the preceding vertex. For k = 2 the two
internal edges are distinct parallel edges with opposite directions of traversal. -/
def Context.polygon (c : Context) (k : Nat) : Net :=
  let b := c.base
  ⟨c.exterior ++ (List.range k).map (fun i => star [b+i,b+k+i,b+2*k+i] (c.portSign i)),
   c.wires ++ (List.range k).flatMap (fun i => edge (b+k+i) (b+2*k+((i+1)%k)))⟩

def Context.square (c : Context) : Net := c.polygon 4

def Context.tree (c : Context) : Net :=
  let k := c.base
  ⟨c.exterior ++ [star [k,k+2,k+5] c.first, star [k+1,k+3,k+4] (!c.first)],
   c.wires ++ edge (k+4) (k+5)⟩

/-- Connect two sockets by a strand. If they were paired already this closes
one circle. Otherwise their former partners become paired. -/
def splice (w : LabelMap) (a b : Nat) : LabelMap × Nat :=
  let x := (w.lookup a).getD a
  let y := (w.lookup b).getD b
  let kept := w.filter (fun (i,j) => i != a && i != b && j != a && j != b)
  if x == b then (kept,1) else (kept ++ edge x y,0)

def Context.smoothing (c : Context) (i j k l : Nat) : Net × Nat :=
  let (w,u) := splice c.wires (c.base+i) (c.base+j)
  let (z,v) := splice w (c.base+k) (c.base+l)
  (⟨c.exterior,z⟩, u+v)

def smoothTerm (w : Poly) (g : Net × Nat) : Poly × Net :=
  (normalize (mul w (List.replicate g.2 0 ++ [18,6])),g.1)

def Context.rhs (c : Context) (w : Poly) : Expr :=
  [(normalize (mul w [3,-1]),c.tree), smoothTerm w (c.smoothing 0 1 2 3),
    smoothTerm w (c.smoothing 0 3 1 2)]

/-- The linear diagram calculus, restricted to the relation needed here.
All its generators are valid also in the quotient with the remaining E6 rules. -/
inductive Derives : Expr → Expr → Prop where
  | refl (x) : Derives x x
  | trans : Derives x y → Derives y z → Derives x z
  | symm : Derives x y → Derives y x
  | append : Derives x y → Derives z t → Derives (x ++ z) (y ++ t)
  | perm : x.Perm y → Derives x y
  | rename (p) {a b f} : a.Renames b f → Derives [(p,a)] [(p,b)]
  | zero (g) : Derives [([],g)] []
  | collect (p q g) : Derives [(p,g),(q,g)] [(normalize (add p q),g)]
  | square (c : Context) (w) : c.valid = true → Derives [(w,c.square)] (c.rhs w)

abbrev Space := Quot Derives
def denote (s : State) : Space := Quot.mk _ (expr s)

theorem denote_eq {s t : State} (h : Derives (expr s) (expr t)) : denote s = denote t :=
  Quot.sound h

end E6Replay.Square
