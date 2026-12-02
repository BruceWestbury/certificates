import Certificates.E6OrdinaryReplay

namespace E6Replay

/-- The very first accepted V2 step witnesses all seven uncollected fillings
in the marked input's common exterior, and proves their collected sum is zero. -/
theorem replayStep_fundamental_derivation {s chart st r}
    (rule : LocalRule.decode st.rule = .ok .fundamental)
    (accepted : replayStep s st (some chart) = .ok r) :
    Fundamental.ExpansionSound s chart st r := by
  cases hc : replayStepCandidate s st (some chart) with
  | error e => simp [replayStep,hc,Except.bind,Bind.bind] at accepted
  | ok u =>
    cases hp : Fundamental.certifyStep s chart st u with
    | error e => simp [replayStep,hc,rule,hp,Bind.bind,Except.bind] at accepted
    | ok proof =>
      have hu : u = r := by
        simpa [replayStep,hc,rule,hp,Bind.bind,Except.bind,pure,Except.pure] using accepted
      subst r
      exact proof.down

/-- Compose the first-step derivation with the actual ordinary JSON replay.
The final state denotes zero in the quotient by the displayed oriented rules. -/
theorem sourceReplay_derivation {s chart st expansion entries final}
    (rule : LocalRule.decode st.rule = .ok .fundamental)
    (initial : replayStep s st (some chart) = .ok expansion)
    (tailOK : replayOrdinaryTail expansion.state entries 1 expansion.outputs.length = .ok final) :
    Fundamental.Derives [] (Square.expr final.1) :=
  (replayStep_fundamental_derivation rule initial).collected.trans
    (.ordinary (replayOrdinaryTail_derivation tailOK))

/-- The same entry point computes the oriented state and carries the proof.
The second component is the number of successfully checked branches. -/
def checkedSourceSteps (s : State) (chart : SourceChart) (st : Step) (entries : List Lean.Json) :
    Check {out : State × Nat // Fundamental.Derives [] (Square.expr out.1)} := do
  match hr : LocalRule.decode st.rule with
  | .ok .fundamental =>
    match hi : replayStep s st (some chart) with
    | .error e => throw s!"step 0: {e}"
    | .ok r =>
      match ht : replayOrdinaryTail r.state entries 1 r.outputs.length with
      | .error e => throw e
      | .ok final => return ⟨final,sourceReplay_derivation hr hi ht⟩
  | _ => throw "step 0: expected the fundamental seven-term relation"

end E6Replay
