# Lean verification of the F₄ and E₆ obstruction polynomials

Reproducibility supplement to Bruce Westbury, *Cubic Jordan algebras are not a series*
([arXiv:2606.23555](https://arxiv.org/abs/2606.23555)). This package verifies
one explicit scalar obstruction in each diagram presentation. The variable
(n) is the value of a detached circle. In each theorem the indicated
polynomial times the empty diagram equals zero in the presented quotient.

## Run from a clean checkout or extracted archive

On Linux or macOS, use Python 3.8 or later, `tar`, and the official Lean
4.30.0 toolchain (including Lake and a working native compiler/linker).
With [Elan](https://lean-lang.org/install/) installed, the pinned toolchain
can be installed once using `elan toolchain install leanprover/lean4:v4.30.0`.

From the directory containing this README run

```sh
python3 verify.py
```

The first run builds the dependencies and both checkers from source.
Allow several minutes and a few GB of disk space. All nine pinned package
sources and both E₆ traces are included. After toolchain installation the
verification runs offline. It requires neither Sage nor a GitHub checkout.
Use `python3 verify.py f4` or `python3 verify.py e6` to reproduce just one case.
The script checks SHA-256 digests, stops at the first failure, and exits with
status zero on success. The all-cases run ends with `PASS: all verification complete.`
Subsequent runs reuse the local build. Extract a fresh copy to repeat a cold build.

## Results

| Case | Monic obstruction polynomial | Multiplier in the original witness |
| --- | --- | --- |
| F₄, t = 16, catalogue index 89 | `n*(n-26)*(n-14)*(n-8)*(n-5)*(n-2)^2*(n+1)*(n+2)` | −9/32 |
| E₆, t = 22, sources 0253 and 0254 with five auxiliary sources | `n^2*(n+3)^2*(n+1)*(n-1)*(n-3)^2*(n-6)*(n-9)*(n-15)*(n-27)` | 144 |

The run prints the derived expanded polynomials as well as the factorizations.
The F₄ module proves the raw relation and the monic relation independently
by rescaling the seven source weights. The E₆ theorem is stated with its
factor 144. Both multipliers are nonzero rational units.

## What to inspect

**E₆.** The Lean sources, `lakefile.lean`, `lake-manifest.json` and
`lean-toolchain` are taken from the certificates commit
`e28f9f7f2aa9357cd5d9149431879a2dca204fe0` (all original Lean source files
are preserved byte for byte). The two-file run checks 663 and 768 stored
combinations, respectively, and 1,093 and 1,258 replacement branches.
It compares the 22-vertex terms by a sign-preserving isomorphism before
forgetting orientations. Their coefficients are 2 for 0253 and 1 for 0254;
the weights −1/2 and 1 cancel them. The closed theorem uses the direct
reduction of all seven sources; the JSON replay provides a separate check.
See [the theorem](Certificates/E6ObstructionClosed.lean),
[the witness](Certificates/E6Obstruction.lean), and the original
[checker documentation](Referee/README-e28f9f7.md).

**F₄.** The referee supplement supplies a new direct verification. It
contracts edge (2,13) of `f4_closed_t16_012` and checks the resulting
four-star against catalogue source 89 (display index 25). For this source
and each of six supporting sources it glues the three trees with coefficient
1 and the three pairings with coefficient −2 into the same four-socket
exterior. The ordinary reductions use the lollipop, bigon, triangle and
square relations. The checker validates socket valences, reconstructs
each polygon in its exterior, suppresses bivalent sockets, counts circles
and checks injective relabellings and the complete edge multiset for
terminal matches. It derives the seven weighted rows and requires the
empty diagram alone with the specified coefficient. The square relation is
an input relation of the presentation used here. See
[the local rules and witness](Certificates/F4Obstruction.lean) and
[the closed theorems](Certificates/F4ObstructionClosed.lean).

**Proof boundary.** The named results are `F4.scalarObstruction` and
`E6Replay.scalarObstruction`. Each closed equality depends on the standard
Lean axioms and one compiler-trusted `native_decide` result establishing
acceptance of its concrete computation. The all-cases run prints the
actual axiom lists. The F₄ raw-witness theorem has its own native check.
The claims concern these witnesses in the stated presentations. They do
not require confluence, completeness of the graph catalogue, or minimality
of either polynomial.

## Data and provenance

- `data/e6/sources_0253.json` and `sources_0254.json` are the two original
  V2 exports supplied for the revision. Their digests are in `SHA256SUMS`.
- Both series use the [cubic-jordan catalogue](https://github.com/BruceWestbury/cubic-jordan/tree/3d802b96e56b17ec903587f94c65c0a1d4967aa8).
  `data/f4/catalogue-record-0089.json` is the record with index 89 from
  `projects/f4/cache/witnesses_t16.json` at that revision.
  `data/f4/elimination.json` records the parent graph6 labels, sites, weights
  and comparison polynomials from the reconstructed witness. These two
  files are for inspection. The F₄ proof computes the result from local
  rules and does not import the listed graph evaluations.
- `vendor/` contains source archives exported from the exact Git revisions in
  `lake-manifest.json`, including upstream licences. The driver extracts them
  under `.lake/offline/` and passes relative path overrides to Lake. No compiled
  proof objects are distributed. The project licence is in [LICENSE](LICENSE).
