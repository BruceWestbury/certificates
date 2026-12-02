# Lean certificates for Theorems 3.3 and 4.3

This supplement to Bruce Westbury’s *Cubic Jordan algebras are not a series* checks one obstruction witness for each theorem. In the following identities, $n$ is the value of a detached circle and $[\varnothing]$ is the empty diagram. [Paper](https://arxiv.org/abs/2606.23555)

**Theorem 3.3 (F₄).** At $t=16$, catalogue source 89 (display index 25) and six supporting source relations give
$$
n(n-26)(n-14)(n-8)(n-5)(n-2)^2(n+1)(n+2)[\varnothing]=0.
$$
The original witness has multiplier $-9/32$. Lean also checks the displayed monic relation by rescaling the source weights. [F4.scalarObstruction](Certificates/F4ObstructionClosed.lean)

**Theorem 4.3 (E₆).** At $t=22$, catalogue source 254 (display index 74), source 253 and five smaller sources give
$$
144n^2(n+3)^2(n+1)(n-1)(n-3)^2(n-6)(n-9)(n-15)(n-27)[\varnothing]=0.
$$
The 22-vertex term of source 254 cancels that of source 253 with weight $-1/2$ while orientations are retained. Both witness multipliers are units in $\mathbb Z[1/6]$. [E6Replay.scalarObstruction](Certificates/E6ObstructionClosed.lean)

## Reproduce both certificates

From the root of a clean checkout or an extracted source archive, run the following command with **Lean 4.30.0**, Lake, a native compiler/linker, Python 3.8 or later, and `tar`.

```sh
python3 verify.py
```

A successful run ends with `PASS: all verification complete.` To check one theorem, run `python3 verify.py f4` or `python3 verify.py e6`. With Elan installed, the toolchain can be obtained with `elan toolchain install leanprover/lean4:v4.30.0`. The verification then runs offline. The repository includes both E₆ traces and the nine pinned dependency sources. Allow several minutes and a few GB for the first build.

## What Lean checks

The inputs are the displayed local relations, the source graphs, the contraction sites and the weights. Lean checks the substitutions in a common exterior, relabellings, circle factors, and rational polynomial arithmetic. It derives the terminal combinations and verifies that every nonempty diagram cancels. The two E₆ traces are also replayed step by step. The derivations use neither tabulated graph evaluations nor a confluence calculation. Each closed obstruction theorem uses one compiler-trusted `native_decide` check for its concrete witness. The command prints the axiom reports.

The certificate code is fixed at commit `64e5475bfb1b69cd1f5e3fbdfa253ca4b0abf9b5`, including the E₆ Lean sources from `e28f9f7f2aa9357cd5d9149431879a2dca204fe0`. The driver verifies the bundled inputs against `SHA256SUMS`. [F₄ witness](Certificates/F4Obstruction.lean) · [E₆ witness](Certificates/E6Obstruction.lean) · [Source catalogue](https://github.com/BruceWestbury/cubic-jordan/tree/3d802b96e56b17ec903587f94c65c0a1d4967aa8)
