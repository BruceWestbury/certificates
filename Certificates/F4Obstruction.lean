import Certificates.E6Cancellation

/-! The F₄ presentation on unoriented cubic multigraphs. Edge lists keep
multiplicities. A context contains an ordered list of distinct degree-one
sockets; every other vertex is cubic. Gluing suppresses the bivalent sockets
and records an isolated circle as a factor of n. -/
namespace F4
open Polynomial
abbrev Check := Except String
abbrev Edge := Nat × Nat
abbrev G := List Edge
abbrev Term := Poly × G
abbrev Expr := List Term

def edge (a b : Nat) : Edge := (min a b,max a b)
def sorted (g : G) : G := (g.map (fun e => edge e.1 e.2)).mergeSort
  (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))
def ends (g : G) := g.flatMap (fun (a,b) => [a,b])
def fresh (g : G) := (ends g).foldl max 0 + 1
def hit (v : Nat) (e : Edge) := e.1 == v || e.2 == v
def other (v : Nat) (e : Edge) := if e.1 == v then e.2 else e.1
def neigh (g : G) (v : Nat) := (g.filter (hit v)).map (other v)

structure Frame where
  outside : G
  ports : List Nat

def Frame.valid (c : Frame) : Bool :=
  let ds := ends c.outside
  c.ports.Nodup && c.ports.all (fun x => ds.count x == 1) &&
    ds.all (fun x => c.ports.contains x || ds.count x == 3)

/-- Each socket is bivalent after filling. Suppress it, or remove the
isolated circle if its two ends have become joined. -/
def suppress (g : G) (v : Nat) : Check (Nat × G) := do
  let rest := g.filter (!hit v ·)
  match g.filter (hit v) with
  | [(a,b)] => if a == v && b == v then return (1,rest) else throw "unpaired socket"
  | [e,f] => return (0,edge (other v e) (other v f) :: rest)
  | _ => throw "socket is not bivalent"

def fill (c : Frame) (w localWeight : Poly) (patch : G) : Check Term := do
  let (loops,g) ← c.ports.foldlM (fun (s : Nat × G) v => do
    let (k,g) ← suppress s.2 v
    return (s.1+k,g)) (0,c.outside ++ patch)
  return (normalize (mul w (List.replicate loops 0 ++ localWeight)), sorted g)

def tree (u a b c d : Nat) : G := [(a,u),(b,u),(u,u+1),(c,u+1),(d,u+1)]
def pair (a b c d : Nat) : G := [(a,b),(c,d)]

def six (c : Frame) (w : Poly) : Check Expr := do
  let [a,b,d,e] := c.ports | throw "expected four fundamental sockets"
  let u := fresh c.outside
  return [← fill c w [1] (tree u a b d e), ← fill c w [-2] (pair a b d e),
          ← fill c w [1] (tree u a d b e), ← fill c w [-2] (pair a d b e),
          ← fill c w [1] (tree u a e b d), ← fill c w [-2] (pair a e b d)]

def polygonEdges : List Nat → G
  | [] => []
  | a::as => (a::as).zip (as ++ [a])

def polygon (c : Frame) := sorted (c.outside ++ polygonEdges c.ports)

/-- Monogon, bigon, triangle and square rules in cyclic socket order. -/
def ordinary (c : Frame) (w : Poly) : Check Expr := do
  let u := fresh c.outside
  match c.ports with
  | [_] => return []
  | [a,b] => return [← fill c w [2,1] [(a,b)]]
  | [a,b,d] => return [← fill c w [1,-1/2] [(a,u),(b,u),(d,u)]]
  | [a,b,d,e] =>
    return [← fill c w [3,-1/2] (tree u a d b e),
      ← fill c w [1,3/2] (pair a b d e), ← fill c w [1,3/2] (pair a e b d),
      ← fill c w [-3,-1/2] (pair a d b e)]
  | _ => throw "unexpected polygon length"

def Renames (g h : G) (f : Nat → Nat) : Prop :=
  ((ends g).eraseDups.map f).Nodup ∧ sorted (g.map (fun (a,b) => edge (f a) (f b))) = sorted h
instance (g h : G) (f : Nat → Nat) : Decidable (Renames g h f) := by unfold Renames; infer_instance

/-- The presented relation: relabelling, linearity, and local replacements
in a common valid exterior. No witness data enter the generators. -/
inductive Derives : Expr → Expr → Prop where
  | refl (s) : Derives s s
  | trans : Derives x y → Derives y z → Derives x z
  | append : Derives x y → Derives z t → Derives (x ++ z) (y ++ t)
  | perm : x.Perm y → Derives x y
  | rename (w) : Renames g h f → Derives [(w,g)] [(w,h)]
  | zero (g) : Derives [([],g)] []
  | collect (p q g) : Derives [(p,g),(q,g)] [(normalize (add p q),g)]
  | fundamental (c w) : c.valid = true → six c w = .ok outs → Derives [] outs
  | reduce (c w) : c.valid = true → ordinary c w = .ok outs → Derives [(w,polygon c)] outs

/-- Proof-producing addition to a labelled terminal combination. -/
private def insert (t : Term) : (s : Expr) → {u : Expr // Derives (t::s) u}
  | [] => if h : t.1 = [] then ⟨[],by simpa [← h] using Derives.zero t.2⟩ else ⟨[t],.refl _⟩
  | a::as =>
    if h : t.2 = a.2 then
      let p := normalize (add t.1 a.1)
      have one : Derives (t::a::as) ((p,a.2)::as) := by
        change Derives ((t.1,t.2)::(a.1,a.2)::as) ((p,a.2)::as)
        rw [h]
        exact (Derives.collect t.1 a.1 a.2).append (.refl as)
      if z : p = [] then ⟨as, one.trans (by rw [z]; exact (Derives.zero _).append (.refl _))⟩
      else ⟨(p,a.2)::as,one⟩
    else
      let tail := insert t as
      ⟨a::tail.val,(Derives.perm (.swap _ _ _)).trans ((Derives.refl [a]).append tail.property)⟩

private def collect : (ts : Expr) → {s : Expr // Derives ts s}
  | [] => ⟨[],.refl _⟩
  | t::ts =>
    let rest := collect ts
    let merged := insert t rest.val
    ⟨merged.val,((Derives.refl [t]).append rest.property).trans merged.property⟩

private def decode (s : String) : Check G := do
  let g ← E6Replay.displayedSource s
  let mut es := []
  for (x,y) in g.partner do
    if x < y then es := edge (← E6Replay.get g.inc x) (← E6Replay.get g.inc y) :: es
  return sorted es

/-- Split the four half-edges left after cutting an edge of a cubic parent
and removing its two endpoints. The four new leaves are the ordered sockets. -/
private def source (g : G) (a b : Nat) : Check Frame := do
  let selected := edge a b
  if a == b || g.count selected != 1 then throw "invalid source edge"
  let rest := g.erase selected
  let attached := (neigh rest a) ++ (neigh rest b)
  if attached.length != 4 || attached.contains a || attached.contains b then throw "invalid endpoints"
  let ext := rest.filter (fun e => !hit a e && !hit b e)
  let ports := (List.range 4).map (fresh g + ·)
  return ⟨sorted (ext ++ attached.zip ports),ports⟩

private def cycle (g : G) : Option (List Nat) := Id.run do
  for (a,b) in g do if a == b then return some [a]
  for e in g do if g.count e > 1 then return some [e.1,e.2]
  let vs := (ends g).eraseDups
  for a in vs do
    let ns := neigh g a
    for b in ns do
      for d in ns do
        if b < d && g.contains (edge b d) then return some [a,b,d]
  for a in vs do
    let ns := neigh g a
    for b in ns do
      for d in ns do
        if b < d then
          for e in neigh g b do
            if e != a && (neigh g d).contains e then return some [a,b,e,d]
  return none

private def asDarts (g : G) : E6Replay.Contribution :=
  let vs := ends g
  let ds := List.range vs.length
  ⟨⟨ds,vs.eraseDups,ds.zip vs,ds.map (fun d => (d,if d%2 == 0 then d+1 else d-1))⟩,
   ds.map (fun d => (d,false)),[1]⟩

/-- Independently identify the four-star obtained by contracting the
designated edge with catalogue source 0089, up to vertex relabelling. -/
private def checkWitnessKey (c : Frame) : Check Unit := do
  let target ← decode "N?C`A@?DOTOc_ok?X??"
  let site := fresh c.outside
  let merge := fun x => if c.ports.contains x then site else x
  let graph := sorted (c.outside.map (fun (a,b) => edge (merge a) (merge b)))
  let (_,vm) ← E6Replay.orientedIso (asDarts graph) (asDarts target)
  if decide (Renames graph target (fun x => (vm.lookup x).getD x)) then return ()
  throw "contracted source differs from catalogue index 89"

/-- The isomorphism search only proposes a vertex map. Check injectivity
and the full undirected edge multiset independently in the presentation. -/
private def terminal (basis : List G) (t : Term) : Check {s : Expr // Derives [t] s} := do
  if t.2.isEmpty then return ⟨[t],.refl _⟩
  for g in basis do
    if g.length != t.2.length then continue
    if let .ok (_,vm) := E6Replay.orientedIso (asDarts t.2) (asDarts g) then
      if h : Renames t.2 g (fun d => (vm.lookup d).getD d) then
        return ⟨[(t.1,g)],.rename t.1 h⟩
  throw s!"unidentified terminal of order {(ends t.2).eraseDups.length}"

private def forest (visit : (t : Term) → Check {s : Expr // Derives [t] s}) :
    (ts : Expr) → Check {s : Expr // Derives ts s}
  | [] => pure ⟨[],.refl _⟩
  | t::ts => do
    let a ← visit t
    let b ← forest visit ts
    let c := collect (a.val ++ b.val)
    return ⟨c.val,(a.property.append b.property).trans c.property⟩

private def reduce (basis : List G) (fuel : Nat) (t : Term) :
    Check {s : Expr // Derives [t] s} := do
  let some p := cycle t.2 | return ← terminal basis t
  match fuel with
  | 0 => throw "exhausted vertex bound"
  | k+1 =>
    let ext := (polygonEdges p).foldl (fun es e => es.erase (edge e.1 e.2)) t.2
    let c : Frame := ⟨ext,p⟩
    if hv : c.valid = true then
      if hg : polygon c = t.2 then
        match hs : ordinary c t.1 with
        | .error e => throw e
        | .ok outs =>
          let rest ← forest (reduce basis k) outs
          have step : Derives [t] outs := by simpa [hg] using Derives.reduce c t.1 hv hs
          return ⟨rest.val,step.trans rest.property⟩
    throw "cycle does not reconstruct the cubic host"

private def basisKeys : List String := [
  "ICOf@pSb?",
  "K?ABEagE`gH_",
  "M??CBBOQcWAgM?H_?",
  "O???C@_UEGQOAgIOCo?i?",
  "O???C@_UEGQOAWL?@o@E?",
  "O?AA@?OaF?IADOIG@o?F?"]

structure Source where
  name : String
  parent : String
  a : Nat
  b : Nat
  weight : Poly

/-- The t16 witness (catalogue index 89) and its six elimination rows.
Each weight enters at the six-term relation, before ordinary reduction. -/
private def sources : List Source := [
  ⟨"t16_089","O???C@_UEGQOAWL?@o@E?",2,13,[1]⟩,
  ⟨"f4_closed_t16_019","O???C@_UEGQOAgIOCo?i?",1,10,[-2]⟩,
  ⟨"f4_closed_t16_012","O???C@_UEGQOAgIOCo?i?",7,13,[-1/2]⟩,
  ⟨"f4_closed_t16_004","O???C@_UEGQOAgIOCo?i?",7,15,[9/2]⟩,
  ⟨"f4_closed_t14_006","M??CBBOQcWAgM?H_?",2,7,[9]⟩,
  ⟨"f4_closed_t12_000","K?ABEagE`gH_",1,6,[-108,63/2,-9/4]⟩,
  ⟨"f4_closed_t10_000","ICOf@pSb?",0,3,[2,3]⟩]

def monicObstruction : Poly :=
  ([0,26,14,8,5,2,2,-1,-2] : List Rat).foldl (fun p r => mul p [-r,1]) [1]

def witnessScalar : Poly := normalize (mul [-9/32] monicObstruction)

private def verify (scale : Rat) (target : Poly) : Check {_log : List String // Derives [] [(target,[])]} := do
  let basis ← basisKeys.mapM decode
  let mut state : {s : Expr // Derives [] s} := ⟨[],.refl _⟩
  let mut log := []
  for row in sources do
    let c ← source (← decode row.parent) row.a row.b
    if row.name == "t16_089" then checkWitnessKey c
    if hv : c.valid = true then
      let w := normalize (smul scale row.weight)
      match hs : six c w with
      | .error e => throw e
      | .ok terms =>
        let r ← forest (fun t => reduce basis ((ends t.2).length+1) t) terms
        let total := collect (state.val ++ r.val)
        have h := (Derives.fundamental c w hv hs).trans r.property
        state := ⟨total.val,(state.property.append h).trans total.property⟩
        log := log ++ [s!"{row.name}: {r.val.length} terminal classes; {state.val.length} classes after collection"]
    else throw s!"invalid source frame: {row.name}"
  if h : state.val = [(target,[])] then
    return ⟨log ++ [s!"F4 derived scalar: {target}"],h ▸ state.property⟩
  throw s!"unexpected F4 terminal combination {state.val.map (fun (p,g) => ((ends g).eraseDups.length,p))}"

def certificate := verify 1 witnessScalar

/-- Dividing every source weight by −9/32 gives the monic witness directly. -/
def monicCertificate := verify (-32/9) monicObstruction

end F4
