import Certificates.E6FundamentalCalculus

namespace E6Replay.Fundamental
open Square Polynomial

/-- Extract a single exterior in raw source labels, using the first occurrence
in chart coordinates. The exported final five raw darts are in socket order. -/
private def exterior (t : Contribution) (chart : SourceChart) (occ : LabelMap) :
    Check (Context × Labels) := do
  let g := t.graph
  let canonical ← (List.range 5).mapM (get occ)
  let ports ← canonical.mapM (get chart.dartMap)
  let [v] := (← ports.mapM (get g.inc)).eraseDups | throw "source sockets do not meet at one vertex"
  ensure (ports == g.star v && ports == (List.range 5).map (g.darts.length - 5 + ·))
    "wrong ordered source darts"
  let base := g.darts.foldl max 0 + 1
  let stars := (g.vertices.erase v).map
    (fun u => (g.star u).map (fun d => (d,t.signs.lookup d)))
  let rawToSocket := ports.zip ((List.range 5).map (base+·))
  let rename := fun d => (rawToSocket.lookup d).getD d
  let wires := g.partner.map (fun (x,y) => (rename x,rename y))
  return (⟨stars,wires,base,false⟩,ports)

/-- From the abstract local dart to the exporter's RHS pattern dart. The
three trees have two internal edges; a spliced strand has no surviving darts. -/
private def patternLabels : Filling → LabelMap
  | .tree a b d e => [(0,0),(a,4),(b,5),(d,7),(e,8),(5,1),(6,3),(7,2),(8,6)]
  | .strand _ a b d => [(a,2),(b,3),(d,4)]

private def branchMap (c : Context) (f : Filling) (r : ReplacementCertificate) (d : Nat) : Nat :=
  let raw := if d < c.base then some d else
    ((patternLabels f).lookup (d-c.base)).bind (fun i => r.afterOccurrence.dartMap.toList.lookup i)
  (raw.bind (fun i => r.relabelling.dartMap.toList.lookup i)).getD r.afterGraph.darts.size

private abbrev Recorded := ReplacementCertificate × Contribution
/-- Exact realization of one semantic term: coefficient equality and a
signed incidence- and partner-preserving renaming onto the recorded output. -/
def Fits (p : Poly × Net) (u : Contribution) : Prop :=
  p.1 = u.coeff ∧ ∃ f, p.2.Renames (diagram u) f

private def checkTerm (c : Context) (w : Poly) (f : Filling) (r : Recorded) :
    Check (PLift (Fits (fillingTerm c w f) r.2)) := do
  let p := fillingTerm c w f
  if hc : p.1 = r.2.coeff then
    if hi : p.2.Renames (diagram r.2) (branchMap c f r.1) then
      return ⟨hc,branchMap c f r.1,hi⟩
  throw "seven-term filling has incorrect coefficient or signed wiring"

def Realizes (expected : Expr) (actual : State) : Prop :=
  ∃ ordered : State, ordered.Perm actual ∧ List.Forall₂ Fits expected ordered

private theorem fits_sum {ps ts} (fits : List.Forall₂ Fits ps ts) :
    Square.Derives ps (expr ts) := by
  induction fits with
  | nil => exact .refl _
  | cons fit _ ih =>
    obtain ⟨hc,f,hi⟩ := fit
    exact (by simpa [term,←hc] using Square.Derives.rename _ hi :
      Square.Derives [_] [term _]).append ih

theorem Realizes.sum {ps ts} (h : Realizes ps ts) : Square.Derives ps (expr ts) := by
  obtain ⟨ordered,perm,fits⟩ := h
  exact (fits_sum fits).trans (.perm (perm.map term))

/-- Consume one recorded branch for each defining summand, allowing the
exporter's order. Equal collected graphs still require separate witnesses. -/
private def matchTerms (c : Context) (w : Poly) : (fs : List Filling) → (rs : List Recorded) →
    Check (PLift (Realizes (fs.map (fillingTerm c w)) (rs.map Prod.snd)))
  | [],rs => do
    if h : rs.map Prod.snd = [] then return ⟨[],h ▸ List.Perm.nil,List.Forall₂.nil⟩
    throw "extra seven-term branch"
  | f::rest,rs => do
    for (r,i) in rs.zipIdx do
      if let .ok one := checkTerm c w f r then
        let remaining := rs.eraseIdx i
        if let .ok tail := matchTerms c w rest remaining then
          if hp : (r.2 :: remaining.map Prod.snd).Perm (rs.map Prod.snd) then
            return ⟨by
              obtain ⟨us,perm,fit⟩ := tail.down
              exact ⟨r.2::us,(perm.cons r.2).trans hp,.cons one.down fit⟩⟩
    throw s!"no matching set of branches at filling {repr f}"

/-- Each named socket is identified with its ordered raw exporter dart by
the actual occurrence-to-chart map. In particular the incoming dart is fixed. -/
def portsAgree (c : Context) (back : Nat → Nat) (t : Contribution) (chart : SourceChart)
    (st : Step) : Prop := ∀ i : Fin 5,
  (st.occurrence.dartMap.toList.lookup i.val).bind (fun d => chart.dartMap.lookup d) = some (back (c.base+i)) ∧
  back (c.base+i) = t.graph.darts.length - 5 + i

instance (c back t chart st) : Decidable (portsAgree c back t chart st) := by
  unfold portsAgree
  infer_instance

structure ExpansionSound (s : State) (chart : SourceChart) (st : Step) (r : StepResult) : Prop where
  commonContext : ∃ t c back, s = [t] ∧ t.coeff = [1] ∧ valid c = true ∧
    (marked c).Renames (diagram t) back ∧ portsAgree c back t chart st ∧
    Realizes (relation c t.coeff) r.outputs.flatten
  branches : Derives [] (expr r.outputs.flatten)
  collected : Derives [] (expr r.state)

/-- Certify that this is the closure of the displayed zero relation. Compare
the marked host as well as all seven outputs with the same signed exterior. -/
def certifyStep (s : State) (chart : SourceChart) (st : Step) (r : StepResult) :
    Check (PLift (ExpansionSound s chart st r)) := do
  let some t := s.head? | throw "missing marked source"
  ensure (t.graph == r.host && r.inputs == [t]) "wrong initial contribution"
  let (c,ports) ← exterior t chart st.occurrence.dartMap.toList
  let back := fun d => if d < c.base then d else ports[d-c.base]?.getD t.graph.darts.length
  if hv : valid c = true then
    if hg : (marked c).Renames (diagram t) back then
      if hs : s = [t] ∧ t.coeff = [1] ∧ portsAgree c back t chart st then
        ensure (r.outputs.length == 7 && st.replacementCertificates.size == 7) "expected seven branches"
        let rs ← (st.replacementCertificates.toList.zip r.outputs).mapM fun (cert,outputs) => do
          let [u] := outputs | throw "expected one oriented contribution in each initial branch"
          return (cert,u)
        let h ← matchTerms c t.coeff fillings rs
        if hp : rs.map Prod.snd = r.outputs.flatten then
          if hc : r.outputs.flatten.foldl insertTerm [] = r.state then
            have fit : Realizes (relation c t.coeff) r.outputs.flatten := hp ▸ h.down
            have branches := (Derives.seven c t.coeff hv).trans (.ordinary (.ofSquare fit.sum))
            have collected := Square.fold_sound [] r.outputs.flatten
            return ⟨{
              commonContext := ⟨t,c,back,hs.1,hs.2.1,hv,hg,hs.2.2,fit⟩
              branches := branches
              collected := branches.trans (.ordinary (.ofSquare (hc ▸ collected)))
            }⟩
        throw "initial collected state differs"
      throw "incorrect initial coefficient or socket identification"
    throw "marked source does not have the displayed orientation"
  throw "invalid oriented five-socket complement"

end E6Replay.Fundamental
