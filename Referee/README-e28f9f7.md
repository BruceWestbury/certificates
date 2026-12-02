# Trivalent Graph Certificates

Lean-checked certificates for obstruction computations in diagrammatic
trivalent graph theories.

This repository accompanies the experimental Sage/Python code in
`cubic-jordan` and `trivalent-graphs`.

The purpose of this repository is *not* to reproduce the large graph
search computations. Instead, it verifies finite exported certificates
produced by those computations.

## Philosophy

The architecture has two layers.

### 1. Certificate generation (Python/Sage)

The Sage code:
- generates closed trivalent graphs,
- constructs source graphs and local substitution sites,
- computes relations,
- performs reductions and evaluations,
- discovers obstruction witnesses,
- exports finite JSON certificates.

These computations are exploratory and computationally intensive.

### 2. Certificate verification (Lean)

Lean reads the exported JSON certificates and verifies:
- graph structure,
- local substitutions,
- occurrence maps,
- replacement correctness,
- reduction traces,
- linear combination arithmetic,
- polynomial identities.

Lean does *not* search for reductions or generate graphs.

The trusted core is therefore reduced to:
- Lean,
- the certificate checker,
- the finite exported certificate data.

## Current target

The initial goal is certification of the F4 obstruction polynomial at
`t = 16`.

The certificate states that certain explicitly listed local relations
evaluate to rational multiples of the obstruction polynomial

\[
n(n-26)(n-14)(n-8)(n-5)(n+1)(n+2)(n-2)^2.
\]

The long-term goal is to extend this to:
- E6 obstruction witnesses,
- reduction traces,
- overlap/critical-pair certificates,
- eventually more general diagrammatic rewriting systems.

## Repository structure

```text
certificates/
    exported JSON certificates

Lean/
    Lean source files

scripts/
    utilities for importing or validating certificates

docs/
    notes and examples
```

The Sage/Python code used to generate the certificates is not required for
verification and is not executed during the checking process.

## Complete oriented E6 replay for source 0253

Run from the repository root with the local V2 source file available.

```bash
lake exe e6_prefix projects/e6/t22/sources_0253.json
```

The checker starts with the distinguished leg incoming. It verifies the
first label conversion, each ordered rule application, bivalent suppression,
loop factors and the final relabellings. It keeps separate coefficients for
the dart orientations on each labelled graph and checks the stored combination
after every step. The regression checks at zero-based steps 193 and 222 follow
the same 12-vertex graph through collection and its subsequent square reduction.
Printed polynomial coefficients are ordered from constant term upwards.

The executable replays every recorded step and reports the zero-based step
index on a substitution or combination failure.

## Oriented 22-vertex cancellation for sources 0254 and 0253

```bash
lake exe e6_cancel projects/e6/t22/sources_0253.json
lake exe e6_cancel projects/e6/t22/sources_0253.json projects/e6/t22/sources_0254.json
```

Both commands replay the stored 0253 trace and independently reduce source 0254
from the graph6 key in record 254 of the E6 t22 witness catalogue
(`BruceWestbury/cubic-jordan`, commit `3d802b96e56b17ec903587f94c65c0a1d4967aa8`,
`projects/e6/cache/witnesses_t22.json`). The unique bivalent neighbour identifies
the incoming leg at the five-star. The checker expands all seven ordered RHS
patterns, then reduces each branch by bigons and squares until it is irreducible.
It compares every terminal 22-vertex contribution with the 0253 term by checking
vertex and dart bijections, incidence, partners, and every dart sign. The weight
of 0253 is `-1/2` in the comparison.

The two-file command also checks the ordered substitutions and intermediate
V2 combinations recorded in the supplied 0254 file. It separately tests its
terminal 22-vertex terms against 0253, including direct sign equality when
the two files use identical graph labels.

## Oriented E6 obstruction

```bash
lake exe e6_obstruction projects/e6/t22/sources_0253.json
```

The checker applies the seven weights at the initial fundamental expansions.
It reduces 0254 at weight 1 and 0253 at weight −1/2, and compares the entire
weighted 0253 row with the stored V2 replay. For the five smaller sources
it constructs the marked five-star from each cubic parent and contraction
interval. The parent keys, intervals, and weights are in
`Certificates/E6Obstruction.lean`.

`reduceSource_sound` proves vanishing for the complete, unfiltered direct
reduction. Each derivation tracks the initial seven terms through every
bigon and square replacement. Across source rows, `collectOriented`
checks a sign-preserving dart renaming at each merge. The theorem
`checkObstruction_sound` proves that acceptance implies the following
equality in the oriented quotient:

$$
144 n^2(n+3)^2(n+1)(n-1)(n-3)^2(n-6)(n-9)(n-15)(n-27)[\varnothing]=0.
$$

Run `lake env lean --run Certificates/E6DirectTests.lean` to check that
the reducer rejects a duplicated tree, a reversed tree, a changed ordinary
coefficient, and an omitted ordinary branch.

### Closed theorem and rational parameters

Build and import `Certificates.E6ObstructionClosed` to use
`E6Replay.scalarObstruction`. It states the quotient equality above with
no hypotheses. `E6Replay.scalarObstruction_derivation` gives the underlying
derivation. This build reruns the seven fixed direct reductions and requires
no JSON input.

The closed theorem uses `native_decide` once to establish that the direct
certificate succeeds. Its axiom report therefore includes one compiler-trusted
computation in addition to `propext`, `Classical.choice`, and `Quot.sound`.
The trace-based soundness theorem remains available from
`Certificates.E6Obstruction` with only those three standard axioms.

`E6Replay.obstructionScalar_eval_zero_iff` proves the rational root list by
kernel-checked arithmetic. `E6Replay.rationalParameter_mem` applies it to
any rational evaluation of the quotient that sends zero to zero and sends
each scalar multiple $p[\varnothing]$ to $p(n)$. Its conclusion is
$n\in\{-3,-1,0,1,3,6,9,15,27\}$.

## Soundness of an accepted oriented square step

`E6Replay.replayStep_square_sound` proves that if `replayStep` accepts a
square step, the input and collected output represent the same element of
the closed oriented diagram quotient in `Certificates/E6SquareCalculus.lean`.
`replayStep_square_branches` gives the equality with the recorded branches
before collection for a single selected contribution.

The presentation glues each filling into the same oriented four-socket
complement. Its three coefficients are `3−n`, `6(n+3)`, and `6(n+3)`,
with one factor of `n` per detached circle. The soundness check witnesses
each gluing by a dart renaming which preserves signed vertex stars and
partners. This supplements the existing V2 checks.

Build with `lake build Certificates.E6SquareCheck`. Run the step-222
negative control with
`lake env lean --run Certificates/E6SquareTests.lean projects/e6/t22/sources_0253.json`.

## Soundness of bigons and of the ordinary replay

`E6Replay.replayStep_bigon_sound` identifies the input of an accepted
bigon step with its collected output in the quotient by the oriented square
and bigon relations. The local factor is `2(n+3)`. If the two boundary
positions are paired in the complement, the smoothing closes a circle and
the factor is `2n(n+3)`.

`E6Replay.replayOrdinaryTail_sound` proves by induction that any successful
sequence of stored steps after the initial expansion preserves the represented
element. The generic V2 replay runs this function on the JSON entries starting
at zero-based step 1.

Build with `lake build Certificates.E6OrdinaryReplay`. Run
`lake env lean --run Certificates/E6BigonTests.lean projects/e6/t22/sources_0253.json`
to check that changing a through-strand orientation or dropping a loop factor
is rejected and that both replay paths agree on the full oriented 0253 state.

## Soundness of the complete stored oriented source relations

`E6Replay.storedReplay_sound` proves that whenever the full V2 checker
returns a final oriented combination, its class in the oriented diagram
quotient is zero. The theorem uses the square, bigon and displayed
seven-term relations. Zero here is the empty *linear combination*.
The empty *diagram* is a basis diagram and can have a nonzero coefficient.

At step 0, `replayStep_fundamental_derivation` matches the seven recorded
outputs bijectively with the three trees of coefficient +1 and four
strand-and-vertex fillings of coefficient −6 in a single exterior. Socket
zero is incoming and the other four sockets are outgoing. The checker
identifies all five positions in the source chart, checks the signed
wiring of every filling, and accounts for strand closures and collection.
`sourceReplay_derivation` composes this zero relation with the ordinary
replay derivation through the last stored step.

Run the full proof-carrying checker on both original traces with

```bash
lake exe e6_cancel projects/e6/t22/sources_0253.json projects/e6/t22/sources_0254.json
```

The two-file run also compares the final oriented 0253 state with the
regression replay and checks its 22-vertex cancellation against 0254. For
the negative controls, run `lake env lean --run Certificates/E6FundamentalTests.lean`
with the same two paths. They check duplication of a tree, reversal of all
orientations, and displacement of the distinguished socket. Each mutation
still gives the original first stored combination after forgetting orientations.
