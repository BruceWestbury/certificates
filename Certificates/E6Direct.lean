import Certificates.E6Prefix
import Certificates.E6DirectCheck

namespace E6Replay
open Polynomial

/-- Source key at zero-based index 254 of the E6 t22 catalogue. -/
def source0254Key := "T??qPPOGA?A?A??E?o??c?B??E?B?C?BA??]"

/-- Decode the catalogue's simple graph before suppressing the bivalent vertex. -/
def displayedSource (key : String) : Check Graph := do
  let bytes := key.toUTF8
  ensure (!bytes.isEmpty) "empty graph6 key"
  let n := bytes[0]!.toNat - 63
  ensure (n > 0 && n < 63 && bytes.data.all (fun b => 63 ≤ b.toNat && b.toNat ≤ 126) &&
    bytes.size == 1 + (n*(n-1)/2+5)/6) "invalid graph6 order or length"
  let mut inc : Labels := []
  let mut bit := 0
  for j in List.range n do
    for i in List.range j do
      if (bytes[1 + bit/6]!.toNat - 63).testBit (5 - bit%6) then inc := i :: j :: inc
      bit := bit + 1
  let ds := List.range inc.length
  let g := Graph.mk ds (List.range n) (ds.zip inc)
    (ds.map (fun d => (d, if d%2 == 0 then d+1 else d-1)))
  g.validate
  return g

/-- Suppress the marked bivalent vertex only. Its neighbour at the five-star
determines boundary position zero even after suppression. -/
def initialSource (g : Graph) : Check (Contribution × Cut) := do
  let [v] := g.vertices.filter (fun x => (g.star x).length == 5) | throw "expected one five-star"
  let [w] := g.vertices.filter (fun x => (g.star x).length == 2) | throw "expected one bivalent vertex"
  let [a,b] := g.star w | throw "invalid bivalent star"
  let x ← get g.partner a
  let y ← get g.partner b
  let [first] := [x,y].filter (fun d => (g.star v).contains d) | throw "ambiguous distinguished edge"
  let ds := g.darts.filter (fun d => d != a && d != b)
  let ps ← ds.mapM fun d => do
    let p ← get g.partner d
    return (d, if d == x then y else if d == y then x else p)
  let host := Graph.mk ds (g.vertices.erase w) (g.inc.filter (fun p => ds.contains p.1)) ps
  host.validate
  let legs := first :: (host.star v).erase first
  let cut ← checkOccurrence host ((List.range 5).zip legs) .fundamental
  let signs ← orient host (legs.map (fun d => (d,d != first))) (some v)
  return (⟨host,signs,[1]⟩,cut)

def initial0254 : Check (Contribution × Cut) := do
  initialSource (← displayedSource source0254Key)

/-- Glue the pattern in its boundary order. Leave bivalent vertices explicit
until normalisation so that even isolated circles carry their loop factor. -/
def substitute (t : Contribution) (cut : Cut) (pat : Pattern) : Check Contribution := do
  let g := t.graph
  let freshD := g.darts.foldl max 0 + 1
  let freshV := g.vertices.foldl max 0 + 1
  let inserted := (List.range pat.vertexOf.length).map (freshD + ·)
  let ports := cut.boundary.zip (pat.boundary.map (freshD + ·))
  let target := fun d => (ports.lookup d).getD d
  let mut p : LabelMap := []
  for d in cut.keptDarts do p := (d, target (← get g.partner d)) :: p
  for (d,e) in ports do p := (e, target (← get g.partner d)) :: p
  for (a,b) in pat.interiorEdges do p := (freshD+a,freshD+b)::(freshD+b,freshD+a)::p
  let raw := Graph.mk (cut.keptDarts ++ inserted)
    (cut.keptVertices ++ (pat.vertexOf.eraseDups.map (freshV + ·)))
    (g.inc.filter (fun e => cut.keptDarts.contains e.1) ++ inserted.zip (pat.vertexOf.map (freshV + ·))) p
  raw.validate
  let norm ← normalise raw
  let identity := fun (ds : Labels) => ds.zip ds
  let geom := Geometry.mk raw norm.graph (identity cut.keptDarts)
    (ports.map (fun (d,e) => (d,e,false))) (identity norm.graph.darts)
    (List.replicate norm.loops 0 ++ pat.coeff) norm.loops
  return ⟨norm.graph, ← geom.transport t.signs, normalize (mul t.coeff geom.factor)⟩

/-- Enumerate simple polygons as walks of outgoing darts. No edge can be
immediately retraced, including at the closing vertex of a bigon. -/
private def walk (g : Graph) (first : Nat) (seen path : Labels)
    (incoming : Nat) : Nat → Check (Option Labels)
  | 0 => do
    let v ← get g.inc incoming
    return if v == first && path.head? != some incoming then some path else none
  | k+1 => do
    let v ← get g.inc incoming
    if seen.contains v then return none
    for d in (g.star v).erase incoming do
      if let some found ← walk g first (v::seen) (path ++ [d]) (← get g.partner d) k then
        return some found
    return none

private def polygon (g : Graph) (k : Nat) : Check (Option Cut) := do
  for (d,v) in g.inc do
    if let some path ← walk g v [v] [d] (← get g.partner d) (k-1) then
      let mut darts := []
      for (out,i) in path.zipIdx do
        let inn ← get g.partner path[(i+k-1)%k]!
        let [leg] := ((g.star (← get g.inc out)).erase inn).erase out | throw "non-cubic polygon"
        darts := darts ++ [leg,inn,out]
      return some (← checkOccurrence g ((List.range darts.length).zip darts)
        (if k == 2 then .bigon else .square))
  return none

def reduction (g : Graph) : Check (Option (LocalRule × Cut)) := do
  if let some cut ← polygon g 2 then return some (.bigon,cut)
  if let some cut ← polygon g 4 then return some (.square,cut)
  return none

structure DirectResult where
  branches : Nat := 0
  leaves : Nat := 0
  terms : State := []

def DirectResult.top (r : DirectResult) := r.terms.filter (fun t => t.graph.vertices.length == 22)

private abbrev Reduced (input : State) :=
  {r : DirectResult // Ordinary.Derives (Square.expr input) (Square.expr r.terms)}

/-- Combine the derivations of all children in their original order. Keep every
leaf until the tree is complete so no filtered projection can enter the proof. -/
private def reduceForest (visit : (t : Contribution) → Check (Reduced [t])) :
    (ts : State) → Check (Reduced ts)
  | [] => pure ⟨{},.ofSquare (.refl _)⟩
  | t::ts => do
    let a ← visit t
    let b ← reduceForest visit ts
    let result := DirectResult.mk (a.val.branches+b.val.branches) (a.val.leaves+b.val.leaves)
      (a.val.terms ++ b.val.terms)
    return ⟨result, by simpa [result,Square.expr] using a.property.append b.property⟩

private def reduceTerm (fuel : Nat) (t : Contribution) : Check (Reduced [t]) := do
  match fuel with
  | 0 => throw "reduction exceeded vertex bound"
  | fuel+1 =>
    let some (rule,cut) ← reduction t.graph |
      return ⟨{leaves := 1, terms := [t]},.ofSquare (.refl _)⟩
    let outputs ← rule.rhs.mapM (substitute t cut)
    ensure (outputs.all (fun u => u.graph.vertices.length < t.graph.vertices.length))
      "reduction did not decrease vertex count"
    let step ← Direct.ordinary t cut rule outputs
    let rest ← reduceForest (reduceTerm fuel) outputs
    return ⟨{rest.val with branches := outputs.length + rest.val.branches},step.down.trans rest.property⟩

/-- A complete reduction at the given polynomial weight. The proof composes
the oriented fundamental relation, every ordinary branch, and final collection. -/
def reduceSourceCertified (source : Graph) (weight : Poly) :
    Check {r : DirectResult // Fundamental.Derives [] (Square.expr r.terms)} := do
  let (host,cut) ← initialSource source
  let t := {host with coeff := normalize weight}
  let outputs ← LocalRule.fundamental.rhs.mapM (substitute t cut)
  let start ← Direct.initial t cut outputs
  let rest ← reduceForest (fun u => reduceTerm (u.graph.vertices.length+1) u) outputs
  let collected := rest.val.terms.foldl insertTerm []
  let result := {rest.val with branches := outputs.length + rest.val.branches, terms := collected}
  return ⟨result,start.down.trans (.ordinary (rest.property.trans
    (.ofSquare (by simpa [result,collected] using Square.fold_sound [] rest.val.terms))))⟩

def reduceSource (source : Graph) (keep : Graph → Bool) : Check DirectResult := do
  let r ← reduceSourceCertified source [1]
  return {r.val with terms := r.val.terms.filter (fun t => keep t.graph)}

/-- The unfiltered result, including its scalar term, denotes zero. -/
theorem reduceSource_sound {source out} (accepted : reduceSource source (fun _ => true) = .ok out) :
    Fundamental.denote out.terms = Fundamental.zero := by
  cases h : reduceSourceCertified source [1] with
  | error e => simp [reduceSource,h,Bind.bind,Except.bind] at accepted
  | ok r =>
    obtain ⟨v,hv⟩ := r
    have allTerms : v.terms.filter (fun _ => true) = v.terms :=
      List.filter_eq_self.mpr (by simp)
    have eqn : v = out := by
      simpa [reduceSource,h,Bind.bind,Except.bind,pure,Except.pure,allTerms] using accepted
    rw [←eqn]
    exact Fundamental.vanishes hv

def reduce0254 : Check DirectResult := do
  reduceSource (← displayedSource source0254Key) (fun g => g.vertices.length == 22)

end E6Replay
