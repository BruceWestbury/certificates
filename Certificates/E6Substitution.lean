import Certificates.E6Graphs

namespace E6Replay
open Polynomial

inductive LocalRule | fundamental | bigon | square deriving BEq, Repr

def LocalRule.decode (s : String) : Check LocalRule :=
  if s == "e6_seven_term" then .ok .fundamental
  else if s == "('I?CaC?qBO', (('DKK', '2*nn + 6'),))" then .ok .bigon
  else if s == "('S???O?@???__C?G?G?C??B?_B@?@`??W_', (('I?CaC?BB?', '6*nn + 18'), ('I?CaC?EAO', '6*nn + 18'), ('K??G`@?_?T?i', '-nn + 3')))" then .ok .square
  else .error s!"unknown E6 rule {s}"

structure Pattern where
  vertexOf : Labels
  interiorEdges : List (Nat × Nat)
  boundary : Labels
  coeff : Poly

def LocalRule.rhs : LocalRule → List Pattern
  | .fundamental =>
    let trees := [[0,4,5,7,8],[0,4,7,5,8],[0,4,7,8,5]]
    let strands := [[0,1,2,3,4],[0,2,1,3,4],[0,2,3,1,4],[0,2,3,4,1]]
    trees.map (fun b => ⟨[0,0,0,1,1,1,2,2,2],[(1,3),(2,6)],b,[1]⟩) ++
      strands.map (fun b => ⟨[0,0,1,1,1],[],b,[-6]⟩)
  | .bigon => [⟨[0,0],[],[0,1],[6,2]⟩]
  | .square => [⟨[0,1,0,1,1,0],[(4,5)],[0,1,2,3],[3,-1]⟩,
                 ⟨[0,0,1,1],[],[0,1,2,3],[18,6]⟩, ⟨[0,1,1,0],[],[0,1,2,3],[18,6]⟩]

structure Cut where
  keptDarts : Labels
  keptVertices : Labels
  boundary : Labels  -- host darts in rule boundary order
  occurrence : LabelMap -- ordered polygon darts, retained for the direct soundness check

def checkOccurrence (g : Graph) (m : LabelMap) (rule : LocalRule) : Check Cut := do
  let k := match rule with | .fundamental => 5 | .bigon => 2 | .square => 4
  let first := rule == .fundamental
  checkInjection m (List.range (if first then k else 3*k)) g.darts
  let boundary ← (List.range k).mapM fun i => get m (if first then i else 3*i)
  let vs ← boundary.mapM (get g.inc)
  if first then
    ensure (vs.eraseDups.length == 1) "fundamental relation must match one vertex"
  else
    ensure vs.Nodup "polygon vertices coincide"
    for i in List.range k do
      for j in [1,2] do
        ensure ((← get g.inc (← get m (3*i+j))) == vs[i]!) "polygon incidence"
      ensure ((← get g.partner (← get m (3*i+2))) == (← get m (3*((i+1)%k)+1))) "polygon edge"
  let keptDarts := g.darts.filter (!(values m).contains ·)
  for d in keptDarts do
    ensure (!(vs.contains (← get g.inc d))) "occurrence omits an incident dart"
  return ⟨keptDarts, g.vertices.filter (!vs.contains ·), boundary,m⟩

structure Geometry where
  raw : Graph
  result : Graph
  context : LabelMap
  boundary : List (Nat × Nat × Bool) -- host dart, raw dart, reversed by splicing
  relabel : LabelMap
  factor : Poly
  loops : Nat

def checkGeometry (host : Graph) (cut : Cut) (r : ReplacementCertificate)
    (pat : Pattern) : Check Geometry := do
  let raw ← Graph.raw r.afterRaw
  let result ← Graph.closed r.afterGraph
  let cd := r.complementIsomorphism.dartMap.toList
  let cv := r.complementIsomorphism.vertexMap.toList
  let am := r.afterOccurrence.dartMap.toList
  let ds := List.range pat.vertexOf.length
  checkInjection cd cut.keptDarts raw.darts
  checkInjection cv cut.keptVertices raw.vertices
  checkInjection am ds raw.darts
  for (d,e) in cd do
    ensure ((← get cv (← get host.inc d)) == (← get raw.inc e)) "context incidence"
    if let some other := cd.lookup (← get host.partner d) then
      ensure ((← get raw.partner e) == other) "context interior edge"
  let boundaryMap := pat.boundary.zip cut.boundary
  let reverseBoundary := cut.boundary.zip pat.boundary
  let contextD := values cd
  let mut insertedV := []
  let mut overlap := []
  for v in pat.vertexOf.eraseDups do
    let star := ds.filter (fun d => pat.vertexOf[d]! == v)
    let imgs ← star.mapM (get am)
    if imgs.any contextD.contains then
      ensure (star.length == 2 && star.all pat.boundary.contains && imgs.all contextD.contains)
        "only a complete boundary strand can overlap the context"
      ensure ((← get raw.partner imgs[0]!) == imgs[1]!) "spliced strand missing from raw result"
      overlap := imgs ++ overlap
    else
      let attached ← imgs.mapM (get raw.inc)
      ensure (attached.eraseDups.length == 1) "inserted vertex split"
      insertedV := attached.head! :: insertedV
  ensure (sameLabels (insertedV ++ values cv) raw.vertices) "raw vertex coverage"
  ensure (sameLabels ((values am).filter (!overlap.contains ·) ++ contextD) raw.darts) "raw dart coverage"
  for (d,e) in pat.interiorEdges do
    ensure ((← get raw.partner (← get am d)) == (← get am e)) "RHS interior edge"
  let mut ports := []
  for (d,h) in boundaryMap do
    let target ← get am d
    let other ← get host.partner h
    let spliced := overlap.contains target
    if let some external := cd.lookup other then
      if spliced then ensure (target == external) "wrong spliced boundary position"
      else ensure ((← get raw.partner target) == external) "wrong boundary attachment"
    else
      let paired ← get reverseBoundary other
      let t ← get am paired
      ensure (!spliced && !overlap.contains t && (← get raw.partner target) == t)
        "wrong attachment between two site legs"
    ports := (h,target,spliced)::ports
  let norm ← normalise raw
  let dm := r.relabelling.dartMap.toList
  checkIso norm.graph result dm r.relabelling.vertexMap.toList
  return ⟨raw,result,cd,ports,dm,List.replicate norm.loops 0 ++ pat.coeff,norm.loops⟩

def Geometry.transport (b : Geometry) (s : Signs) : Check Signs := do
  let kept ← b.context.mapM fun (d,e) => return (e,← signAt s d)
  let ports ← b.boundary.mapM fun (h,d,spliced) => do
    let x ← signAt s h
    return (d,if spliced then !x else x)
  let rawSigns ← orient b.raw (ports ++ kept)
  let moved ← b.relabel.mapM fun (d,e) => return (e,← signAt rawSigns d)
  orient b.result moved

end E6Replay
