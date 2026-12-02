import Certificates.E6Source0253
import Certificates.E6Substitution
import Lean.Data.Json.Parser

/-! Executable replay of the complete 0253 trace. States use the V2 labelled
graphs, with one exact coefficient per dart orientation. Geometry is shared
between contributions; each one's boundary signs are checked separately. -/
namespace E6Replay
open Polynomial

structure Contribution where
  graph : Graph
  signs : Signs
  coeff : Poly
  deriving Inhabited, DecidableEq

abbrev State := List Contribution

def insertTerm (s : State) (t : Contribution) : State :=
  if t.coeff.isEmpty then s else
  match s with
  | [] => [t]
  | h::rest =>
    if h.graph == t.graph && h.signs == t.signs then
      let c := normalize (add h.coeff t.coeff)
      if c.isEmpty then rest else { h with coeff := c }::rest
    else h :: insertTerm rest t

def total (s : State) : Poly := normalize (s.foldl (fun c t => add c t.coeff) [])

def compareForgotten (s : State) (stored : LinearCombination) : Check Unit := do
  let actual := s.foldl (fun a t => insertTerm a { t with signs := [] }) []
  let mut expected := []
  for t in stored.terms do
    expected := insertTerm expected ⟨← Graph.closed t.graph,[],← StepChecker.parseCoeff t.coefficient⟩
  ensure (actual.length == expected.length && actual.all (fun t => expected.any
    (fun u => t.graph == u.graph && Polynomial.beq t.coeff u.coeff)))
    "forgetting orientations does not give the stored combination"

structure CheckedBranch where
  index : Nat
  geometry : Geometry

def resolveBranch (g : Graph) (cut : Cut) (r : ReplacementCertificate)
    (rule : LocalRule) : Check CheckedBranch := do
  let mut candidates := []
  let mut errors := []
  for (pat,i) in rule.rhs.zipIdx do
    match checkGeometry g cut r pat with
    | .ok b => candidates := ⟨i,b⟩::candidates
    | .error e => errors := s!"RHS {i}: {e}"::errors
  match candidates with
  | [b] => return b
  | [] => throw (String.intercalate "; " errors.reverse)
  | _ => throw "ambiguous ordered RHS"

structure StepResult where
  state : State
  host : Graph
  inputs : State
  outputs : List State  -- one list per recorded RHS, before collection

def replayStepCandidate (s : State) (st : Step) (first : Option SourceChart) : Check StepResult := do
  let rule ← LocalRule.decode st.rule
  ensure ((rule == .fundamental) == first.isSome) "unexpected fundamental expansion"
  let some rc0 := st.replacementCertificates[0]? | throw "missing replacement witnesses"
  let host ← Graph.closed rc0.beforeGraph
  let (inputs,others) := s.partition (fun t => t.graph == host)
  ensure (!inputs.isEmpty) "selected graph absent"
  let m := st.occurrence.dartMap.toList
  let source := first.elim host SourceChart.graph
  let cut ← checkOccurrence source m rule
  let mut seen := []
  let mut outputs := []
  let mut next := others
  for (r,i) in st.replacementCertificates.toList.zipIdx do
    let checked : Check (Nat × State) := do
      ensure ((← Graph.closed r.beforeGraph) == host &&
        r.beforeOccurrence.dartMap == st.occurrence.dartMap) "inconsistent selected occurrence"
      if let some chart := first then
        -- The raw expansion keeps the old context labels. Its isomorphism
        -- must agree with the independently validated source chart on them.
        for (a,b) in r.complementIsomorphism.dartMap do
          ensure ((← get chart.dartMap a) == b) "first-step context dart label"
        for (a,b) in r.complementIsomorphism.vertexMap do
          ensure ((← get chart.vertexMap a) == b) "first-step context vertex label"
      let b ← resolveBranch source cut r rule
      let terms ← inputs.mapM fun t => do
        let signs := first.elim t.signs SourceChart.signs
        let moved ← b.geometry.transport signs
        return Contribution.mk b.geometry.result moved (normalize (mul t.coeff b.geometry.factor))
      ensure (Polynomial.beq (total terms) (← StepChecker.parseCoeff r.coefficient))
        "recorded coefficient differs from oriented inputs times rule and loop factors"
      return (b.index,terms)
    let (idx,terms) ← checked.mapError (fun e => s!"branch {i}: {e}")
    seen := idx::seen
    outputs := terms::outputs
    next := terms.foldl insertTerm next
  ensure (sameLabels seen (List.range rule.rhs.length)) "missing or repeated RHS"
  compareForgotten next st.after
  return ⟨next,host,inputs,outputs.reverse⟩

end E6Replay
