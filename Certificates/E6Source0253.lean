import Certificates.E6Graphs

namespace E6Replay

def source0253Key := "T??Xa_gQ@?G????B?_OCG?Q??a??cC?BA??]"

/-- The exporter's canonical coordinate chart for the first occurrence in 0253.
V2 stores the *raw* host. These labelled incidence and partner tables specify
the other end of the isomorphism that we reconstruct and check at run time. -/
private def canonicalSource : Graph :=
  let ds := List.range 62
  ⟨ds, List.range 20,
   ds.zip [19,19,19,19,19,12,12,10,11,9,5,6,7,8,5,6,7,8,9,10,11,13,1,1,2,2,3,4,3,4,4,
     3,0,1,2,0,0,5,6,7,8,9,12,10,11,13,13,15,16,14,14,15,16,17,18,17,18,15,16,14,17,18],
   ds.zip [58,57,59,60,61,7,8,5,6,21,26,27,28,29,22,23,24,25,32,30,31,9,14,15,16,17,10,11,
     12,13,19,20,18,35,36,33,34,47,48,53,54,49,50,51,52,55,56,37,38,41,42,43,44,39,40,45,46,
     1,0,2,3,4]⟩

/-- Verify a witness identifying the subdivided raw source with its graph6
key. The subdivision recovers the distinguished degree-two neighbour.
The vertex bijection is evidence; every edge of the graph6 is compared. -/
private def checkSourceKey (raw : Graph) (atLeg : Nat) : Check Unit := do
  let perm := [13,16,4,10,11,19,7,9,12,8,2,5,6,1,15,14,3,18,17,20,0]
  let vm := (List.range 21).zip perm
  checkBijection vm (List.range 21) (List.range 21)
  let edge := fun (a b : Nat) => 21 * min a b + max a b
  let mut edges := []
  for (d,e) in raw.partner do
    if d < e then
      let a ← get vm (← get raw.inc d)
      let b ← get vm (← get raw.inc e)
      if d == atLeg || e == atLeg then
        let middle ← get vm 20
        edges := edge a middle :: edge b middle :: edges
      else edges := edge a b :: edges
  let bytes := source0253Key.toUTF8
  ensure (bytes[0]!.toNat == 63+21) "source key order"
  let mut expected := []
  let mut bit := 0
  for j in List.range 21 do
    for i in List.range j do
      let w := bytes[1 + bit/6]!.toNat - 63
      if w.testBit (5 - bit%6) then expected := edge i j :: expected
      bit := bit + 1
  ensure (sameLabels edges expected) "distinguished edge does not recover the specified graph6 source"

structure SourceChart where
  graph : Graph
  dartMap : LabelMap
  vertexMap : LabelMap
  signs : Signs

def sourceChart (raw : Graph) (occ : LabelMap) (iso : DartVertexMap) : Check SourceChart := do
  let g := canonicalSource
  g.validate
  let rawSite := 19
  ensure (raw.vertices == List.range 20 && raw.darts == List.range 62) "wrong source size"
  let kept := iso.dartMap.toList
  let keptV := iso.vertexMap.toList
  let ds := g.star 19
  checkBijection kept (g.darts.filter (!ds.contains ·)) (raw.darts.filter (!(raw.star rawSite).contains ·))
  checkBijection keptV (g.vertices.erase 19) (raw.vertices.erase rawSite)
  -- Each missing dart is forced by its partner in the retained context.
  let missing ← ds.mapM fun d => do
    let outside ← get kept (← get g.partner d)
    return (d, ← get raw.partner outside)
  let dm := missing ++ kept
  let vm := (19,rawSite)::keptV
  checkIso g raw dm vm
  checkBijection occ (List.range 5) ds
  let site ← (List.range 5).mapM fun i => do get dm (← get occ i)
  ensure (site == [57,58,59,60,61]) "boundary positions disagree with the ordered source site"
  checkSourceKey raw site.head!
  let seeds ← (List.range 5).mapM fun i => return (← get occ i, i != 0)
  return ⟨g,dm,vm,← orient g seeds (some 19)⟩

end E6Replay
