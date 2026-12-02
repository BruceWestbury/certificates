import Certificates.E6SquareCheck

namespace E6Replay

theorem replayStep_bigon_derivation {s st first r}
    (rule : LocalRule.decode st.rule = .ok .bigon)
    (accepted : replayStep s st first = .ok r) :
    Square.StepSoundFor Ordinary.Derives s r := by
  cases hc : replayStepCandidate s st first with
  | error e => simp [replayStep,hc,Except.bind,Bind.bind] at accepted
  | ok u =>
    cases hp : Square.certifyBigonStep s st u with
    | error e => simp [replayStep,hc,rule,hp,Bind.bind,Except.bind] at accepted
    | ok proof =>
      have hu : u = r := by simpa [replayStep,hc,rule,hp,Bind.bind,Except.bind,pure,Except.pure] using accepted
      subst r
      exact proof.down

theorem replayStep_bigon_sound {s st first r}
    (rule : LocalRule.decode st.rule = .ok .bigon)
    (accepted : replayStep s st first = .ok r) : Ordinary.denote s = Ordinary.denote r.state :=
  Ordinary.denote_eq (replayStep_bigon_derivation rule accepted).collected

theorem replayStep_bigon_branch {t st first r}
    (rule : LocalRule.decode st.rule = .ok .bigon)
    (accepted : replayStep [t] st first = .ok r) (selected : t.graph = r.host) :
    Ordinary.denote [t] = Ordinary.denote r.outputs.flatten := by
  simpa [Square.uncollected,selected] using
    Ordinary.denote_eq (replayStep_bigon_derivation rule accepted).branches

/-- No initial source chart is available after the seven-term expansion. Every
step which succeeds in this mode is a sound ordinary diagram reduction. -/
theorem replayStep_ordinary_derivation {s st r} (accepted : replayStep s st none = .ok r) :
    Ordinary.Derives (Square.expr s) (Square.expr r.state) := by
  cases hr : LocalRule.decode st.rule with
  | error e =>
    cases hc : replayStepCandidate s st none <;>
      simp [replayStep,hc,hr,Bind.bind,Except.bind] at accepted
  | ok rule =>
    cases rule with
    | fundamental =>
      cases hc : replayStepCandidate s st none <;>
        simp [replayStep,hc,hr,Bind.bind,Except.bind,throw] at accepted
    | square => exact .ofSquare (replayStep_square_derivation hr accepted).collected
    | bigon => exact (replayStep_bigon_derivation hr accepted).collected

/-- Replay the raw JSON entries after the initial expansion. Carry the original
zero-based index for diagnostics and the number of accepted replacement branches. -/
def replayOrdinaryTail (s : State) (entries : List Lean.Json) (index count : Nat) :
    Check (State × Nat) :=
  match entries with
  | [] => .ok (s,count)
  | entry::rest =>
    match decodeStep entry with
    | .error e => .error s!"step {index}: {e}"
    | .ok st =>
      match replayStep s st none with
      | .error e => .error s!"step {index}: {e}"
      | .ok r => replayOrdinaryTail r.state rest (index+1) (count+r.outputs.length)

/-- Induction over the actual stored-trace replay, starting at any state.
The only hypothesis is that this call returned successfully. -/
theorem replayOrdinaryTail_derivation {s entries index count out}
    (accepted : replayOrdinaryTail s entries index count = .ok out) :
    Ordinary.Derives (Square.expr s) (Square.expr out.1) := by
  induction entries generalizing s index count with
  | nil =>
    have h : (s,count) = out := by simpa [replayOrdinaryTail] using accepted
    rw [← h]
    exact .ofSquare (.refl _)
  | cons entry rest ih =>
    cases hd : decodeStep entry with
    | error e => simp [replayOrdinaryTail,hd] at accepted
    | ok st =>
      cases hr : replayStep s st none with
      | error e => simp [replayOrdinaryTail,hd,hr] at accepted
      | ok r =>
        have tail := ih (by simpa only [replayOrdinaryTail,hd,hr] using accepted)
        exact (replayStep_ordinary_derivation hr).trans tail

theorem replayOrdinaryTail_sound {s entries index count out}
    (accepted : replayOrdinaryTail s entries index count = .ok out) :
    Ordinary.denote s = Ordinary.denote out.1 :=
  Ordinary.denote_eq (replayOrdinaryTail_derivation accepted)

end E6Replay
