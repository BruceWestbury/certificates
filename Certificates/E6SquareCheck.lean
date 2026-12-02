import Certificates.E6BigonCalculus

namespace E6Replay.Square
open Polynomial

/-- Construct a candidate common exterior and a map from its polygon closure
back to the host. Their mathematical properties are checked separately. -/
private def cutContext (k : Nat) (t : Contribution) (occ : LabelMap) :
    Check (Context × LabelMap) := do
  let g := t.graph
  let base := g.darts.foldl max 0 + 1
  let ids := List.range k
  let ports ← ids.mapM (fun i => get occ (3*i))
  let site ← ports.mapM (get g.inc)
  let stars := (g.vertices.filter (!site.contains ·)).map
    (fun v => (g.star v).map (fun d => (d,t.signs.lookup d)))
  let boundary := ports.zip (ids.map (base+·))
  let relabel := fun d => (boundary.lookup d).getD d
  let frame := (stars.flatten.map Prod.fst) ++ ports
  let wires := (g.partner.filter (fun p => frame.contains p.1)).map
    (fun (x,y) => (relabel x,relabel y))
  let back ← ids.mapM fun i => do
    return [(base+i,← get occ (3*i)),(base+k+i,← get occ (3*i+2)),
      (base+2*k+i,← get occ (3*i+1))]
  let c := Context.mk stars wires base (← signAt t.signs ports.head!)
  return (c,back.flatten)

abbrev Recorded := ReplacementCertificate × Contribution

/-- On exterior darts use the recorded complement bijection; on new darts
use the RHS occurrence. Both then pass through the final relabelling. -/
private def rhsMap (c : Context) (r : ReplacementCertificate) (d : Nat) : Nat := Id.run do
  let raw := if d < c.base then r.complementIsomorphism.dartMap.toList.lookup d
    else r.afterOccurrence.dartMap.toList.lookup (d-c.base)
  return ((raw.bind (fun x => r.relabelling.dartMap.toList.lookup x))).getD (r.afterGraph.darts.size)

private def certifyTerm (c : Context) (p : Poly × Net) (r : Recorded) :
    Check (PLift (Derives [p] [term r.2])) := do
  if hc : p.1 = r.2.coeff then
    if h : p.2.Renames (diagram r.2) (rhsMap c r.1) then
      return ⟨by simpa only [term, ←hc] using Derives.rename p.1 h⟩
  throw "branch coefficient, wiring or dart orientation differs"

private def ordered (c : Context) (w : Poly) (a b d : Recorded) :
    Check (PLift (Derives (c.rhs w) (expr [a.2,b.2,d.2]))) := do
  let h ← certifyTerm c (normalize (mul w [3,-1]),c.tree) a
  let u ← certifyTerm c (smoothTerm w (c.smoothing 0 1 2 3)) b
  let v ← certifyTerm c (smoothTerm w (c.smoothing 0 3 1 2)) d
  return ⟨h.down.append (u.down.append v.down)⟩

private def checkSquareRow (t : Contribution) (occ : LabelMap) (row : List Recorded) :
    Check (PLift (Derives [term t] (expr (row.map Prod.snd)))) := do
  let (c,back) ← cutContext 4 t occ
  if hv : c.valid = true then
    if hg : c.square.Renames (diagram t) (fun d => (back.lookup d).getD d) then
      let some a := row[0]? | throw "missing first square branch"
      let some b := row[1]? | throw "missing second square branch"
      let some d := row[2]? | throw "missing third square branch"
      for (x,y,z) in [(a,b,d),(a,d,b),(b,a,d),(b,d,a),(d,a,b),(d,b,a)] do
        if let .ok out := ordered c t.coeff x y z then
          if hp : (expr [x.2,y.2,z.2]).Perm (expr (row.map Prod.snd)) then
            return ⟨(Derives.rename t.coeff hg).symm.trans
              ((Derives.square c t.coeff hv).trans (out.down.trans (.perm hp)))⟩
      throw "recorded branches do not realise the three ordered square fillings"
    throw "square closure does not give the oriented input"
  throw "ill-formed oriented four-socket complement"

private def checkBigonRow (t : Contribution) (occ : LabelMap) : (row : List Recorded) →
    Check (PLift (Ordinary.Derives [term t] (expr (row.map Prod.snd))))
  | [a] => do
    let (c,back) ← cutContext 2 t occ
    if hv : c.validFor 2 = true then
      if hg : (c.polygon 2).Renames (diagram t) (fun d => (back.lookup d).getD d) then
        let out ← certifyTerm c (Ordinary.bigonRhs c t.coeff) a
        return ⟨(Ordinary.Derives.ofSquare (Derives.rename t.coeff hg).symm).trans
          ((Ordinary.Derives.bigon c t.coeff hv).trans (.ofSquare out.down))⟩
      throw "bigon closure does not give the oriented input"
    throw "ill-formed oriented two-socket complement"
  | _ => throw "expected one bigon filling"

/-- Both rule checks use the same proof that all input orientations are
accounted for and that collecting their branch outputs preserves their sum. -/
private structure RowChecker where
  Rel : Expr → Expr → Prop
  lift : ∀ {x y}, Derives x y → Rel x y
  append : ∀ {x y z t}, Rel x y → Rel z t → Rel (x ++ z) (y ++ t)
  trans : ∀ {x y z}, Rel x y → Rel y z → Rel x z
  check : (t : Contribution) → LabelMap → (row : List Recorded) →
    Check (PLift (Rel [term t] (expr (row.map Prod.snd))))

private def squareChecker : RowChecker :=
  ⟨Derives,id,Derives.append,Derives.trans,checkSquareRow⟩
private def bigonChecker : RowChecker :=
  ⟨Ordinary.Derives,Ordinary.Derives.ofSquare,Ordinary.Derives.append,
    Ordinary.Derives.trans,checkBigonRow⟩

/-- Accumulate the terms actually produced by the candidate checker in rows,
one row per input orientation. Bypassed terms are copied. -/
private def checkInputs (checker : RowChecker) (st : Step) (r : StepResult) (s : State) (i : Nat) :
    Check {raw : State // checker.Rel (expr s) (expr raw)} := do
  match s with
  | [] => return ⟨[],checker.lift (.refl _)⟩
  | t::ts =>
    if t.graph == r.host then
      let row ← (st.replacementCertificates.toList.zip r.outputs).mapM fun (cert,outputs) =>
        match outputs[i]? with
        | some u => pure (cert,u)
        | none => throw "missing output for this oriented input"
      let h ← checker.check t st.occurrence.dartMap.toList row
      let rest ← checkInputs checker st r ts (i+1)
      return ⟨row.map Prod.snd ++ rest.val, by
        simpa only [expr,List.map_append,List.map_cons] using checker.append h.down rest.property⟩
    else
      let rest ← checkInputs checker st r ts i
      return ⟨t::rest.val,checker.append (checker.lift (.refl [term t])) rest.property⟩

private theorem insert_sound (s : State) (t : Contribution) :
    Derives (term t :: expr s) (expr (insertTerm s t)) := by
  by_cases ht : t.coeff = []
  · have hz : Derives [term t] [] := by simpa [term,ht] using Derives.zero (diagram t)
    cases s <;> simpa [insertTerm,ht,expr] using hz.append (Derives.refl _)
  · induction s with
    | nil => simpa [insertTerm,ht,expr] using Derives.refl [term t]
    | cons a s ih =>
      by_cases same : a.graph = t.graph ∧ a.signs = t.signs
      · have hd : diagram t = diagram a := by simp [diagram,same.1,same.2]
        let c := normalize (add a.coeff t.coeff)
        have comb : Derives [term a,term t] [(c,diagram a)] := by
          simpa [term,c,hd] using Derives.collect a.coeff t.coeff (diagram a)
        have swap : Derives (term t :: term a :: expr s) (term a :: term t :: expr s) :=
          .perm (.swap _ _ _)
        have h := swap.trans (comb.append (.refl (expr s)))
        by_cases hc : c = []
        · have hz := (Derives.zero (diagram a)).append (.refl (expr s))
          rw [hc] at h
          change normalize (add a.coeff t.coeff) = [] at hc
          simpa [insertTerm,ht,same.1,same.2,hc,expr]
            using h.trans hz
        · change normalize (add a.coeff t.coeff) ≠ [] at hc
          simpa [insertTerm,ht,same.1,same.2,hc,expr,term,diagram,c] using h
      · have sw : Derives (term t :: term a :: expr s) (term a :: term t :: expr s) :=
          .perm (.swap _ _ _)
        simpa [insertTerm,ht,same,expr] using sw.trans ((Derives.refl [term a]).append ih)

private theorem fold_sound (s ts : State) :
    Derives (expr (s ++ ts)) (expr (ts.foldl insertTerm s)) := by
  induction ts generalizing s with
  | nil => simp [Derives.refl]
  | cons t ts ih =>
    have h := ((Derives.perm (List.perm_append_singleton (term t) (expr s))).trans
      (insert_sound s t)).append (Derives.refl (expr ts))
    exact (by simpa [expr,List.append_assoc] using h : Derives (expr (s ++ t::ts))
      (expr (insertTerm s t ++ ts))).trans (ih (insertTerm s t))

def uncollected (s : State) (r : StepResult) : State :=
  s.filter (fun t => !(t.graph == r.host)) ++ r.outputs.flatten

structure StepSoundFor (R : Expr → Expr → Prop) (s : State) (r : StepResult) : Prop where
  branches : R (expr s) (expr (uncollected s r))
  collected : R (expr s) (expr r.state)

private def certifyRows (checker : RowChecker) (s : State) (st : Step) (r : StepResult) :
    Check (PLift (StepSoundFor checker.Rel s r)) := do
  let rows ← checkInputs checker st r s 0
  let others := s.filter (fun t => !(t.graph == r.host))
  let outputs := r.outputs.flatten
  if hp : rows.val.Perm (others ++ outputs) then
    if he : outputs.foldl insertTerm others = r.state then
      have branches := checker.trans rows.property (checker.lift (.perm (hp.map term)))
      return ⟨⟨branches, checker.trans branches (checker.lift (he ▸ fold_sound others outputs))⟩⟩
  throw "oriented collection differs from the checked oriented outputs"

abbrev StepSound := StepSoundFor Derives

def certifyStep (s : State) (st : Step) (r : StepResult) : Check (PLift (StepSound s r)) :=
  certifyRows squareChecker s st r

def certifyBigonStep (s : State) (st : Step) (r : StepResult) :
    Check (PLift (StepSoundFor Ordinary.Derives s r)) := certifyRows bigonChecker s st r

end E6Replay.Square

namespace E6Replay

/-- Each ordinary step checks a derivation in its local diagram calculus. -/
def replayStep (s : State) (st : Step) (first : Option SourceChart) : Check StepResult := do
  let r ← replayStepCandidate s st first
  match ← LocalRule.decode st.rule with
  | .square => let _ ← Square.certifyStep s st r; return r
  | .bigon => let _ ← Square.certifyBigonStep s st r; return r
  | .fundamental =>
    if first.isSome then return r else throw "unexpected fundamental expansion"

theorem replayStep_square_derivation {s st first r}
    (rule : LocalRule.decode st.rule = .ok .square)
    (accepted : replayStep s st first = .ok r) : Square.StepSound s r := by
  cases hc : replayStepCandidate s st first with
  | error e => simp [replayStep,hc,Except.bind,Bind.bind] at accepted
  | ok u =>
    cases hp : Square.certifyStep s st u with
    | error e => simp [replayStep,hc,rule,hp,Bind.bind,Except.bind] at accepted
    | ok proof =>
      have hu : u = r := by simpa [replayStep,hc,rule,hp,Bind.bind,Except.bind,pure,Except.pure] using accepted
      subst r
      exact proof.down

theorem replayStep_square_sound {s st first r}
    (rule : LocalRule.decode st.rule = .ok .square)
    (accepted : replayStep s st first = .ok r) : Square.denote s = Square.denote r.state :=
  Square.denote_eq (replayStep_square_derivation rule accepted).collected

/-- For one selected contribution the theorem gives the sum of the three
actual branch outputs, before collection. Its input coefficient is arbitrary. -/
theorem replayStep_square_branches {t st first r}
    (rule : LocalRule.decode st.rule = .ok .square)
    (accepted : replayStep [t] st first = .ok r) (selected : t.graph = r.host) :
    Square.denote [t] = Square.denote r.outputs.flatten := by
  simpa [Square.uncollected,selected] using
    Square.denote_eq (replayStep_square_derivation rule accepted).branches

/-- The equality descends to any further quotient of the diagram presentation,
including one imposing additional local relations. -/
theorem replayStep_square_sound_in {M : Sort _} (interpret : Square.Expr → M)
    (respect : ∀ a b, Square.Derives a b → interpret a = interpret b)
    {s st first r} (rule : LocalRule.decode st.rule = .ok .square)
    (accepted : replayStep s st first = .ok r) :
    interpret (Square.expr s) = interpret (Square.expr r.state) :=
  respect _ _ (replayStep_square_derivation rule accepted).collected

end E6Replay
