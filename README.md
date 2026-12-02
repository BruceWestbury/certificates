# Lean certificates for the F₄ and E₆ obstruction polynomials

The exceptional Lie groups F₄ and E₆ occur as symmetries of the Albert algebra, the 27-dimensional exceptional cubic Jordan algebra. F₄ acts on its 26-dimensional trace-free part, and E₆ preserves the cubic norm on the full 27-dimensional space. If we keep the diagram relations for each example but allow the dimension to vary, which values are possible? In each case, the relations force the dimension parameter to be a root of an explicit polynomial.

In each calculation the diagrams are graphs with three edges meeting at each vertex. The F₄ graphs have unoriented edges. The E₆ graphs have arrows, with all three arrows pointing into or out of each vertex. A detached circle has value $n$, the dimension parameter. The empty diagram $[\varnothing]$ has value $1$ in a scalar evaluation.

Each certificate gives an explicit linear combination of instances of the defining relation. Lean applies the local reduction rules and checks that every nonempty diagram cancels. What remains is a relation $p(n)[\varnothing]=0$. Consequently, any evaluation satisfying the diagram relations must have $p(n)=0$. This is the obstruction.

## The two polynomials

**F₄.** The monic obstruction polynomial is

$$
p_F(n)=n(n-26)(n-14)(n-8)(n-5)(n-2)^2(n+1)(n+2).
$$

The calculation uses catalogue source 89 at 16 vertices (display index 25) and six supporting relations. Their weighted sum gives $-\tfrac{9}{32}p_F(n)[\varnothing]=0$. Lean also checks the monic relation directly by rescaling the weights. [F₄ theorem in Lean](Certificates/F4ObstructionClosed.lean)

**E₆.** The monic obstruction polynomial is

$$
p_E(n)=n^2(n+3)^2(n+1)(n-1)(n-3)^2(n-6)(n-9)(n-15)(n-27).
$$

Here catalogue source 254 at 22 vertices (display index 74) is combined with $-\tfrac12$ times source 253. Their 22-vertex terms cancel with the arrows preserved. Five smaller source relations eliminate the remaining nonempty diagrams, giving $144p_E(n)[\varnothing]=0$. The factor $144$ is invertible over $\mathbb Z[1/6]$, so this gives the monic relation. [E₆ theorem in Lean](Certificates/E6ObstructionClosed.lean)

The diagrammatic presentations and their algebraic motivation are given in Bruce Westbury’s arXiv preprint. The two obstruction polynomials appear in Theorems 3.3 and 4.3 of [*Cubic Jordan algebras are not a series* (arXiv:2606.23555)](https://arxiv.org/abs/2606.23555).

## Reproduce both certificates

From the root of a clean checkout or an extracted source archive, run the following command with **Lean 4.30.0**, Lake, a native compiler/linker, Python 3.8 or later, and `tar`.

```sh
python3 verify.py
```

A successful run ends with `PASS: all verification complete.` To check one theorem, run `python3 verify.py f4` or `python3 verify.py e6`. With Elan installed, the toolchain can be obtained with `elan toolchain install leanprover/lean4:v4.30.0`. The verification then runs offline. The repository includes both E₆ traces and the nine pinned dependency sources. Allow several minutes and a few GB for the first build.

## What Lean checks

The inputs are the local relations encoded in Lean, the source graphs, the contraction sites and the weights. Lean checks the substitutions in a common exterior, relabellings, circle factors, and rational polynomial arithmetic. It derives the terminal combinations and verifies that every nonempty diagram cancels. The two E₆ traces are also replayed step by step. The derivations use neither tabulated graph evaluations nor a confluence calculation. Each closed obstruction theorem uses one compiler-trusted `native_decide` check for its concrete witness. The command prints the axiom reports.

The certificate code is fixed at commit `64e5475bfb1b69cd1f5e3fbdfa253ca4b0abf9b5`, including the E₆ Lean sources from `e28f9f7f2aa9357cd5d9149431879a2dca204fe0`. The driver verifies the bundled inputs against `SHA256SUMS`. [F₄ witness](Certificates/F4Obstruction.lean) · [E₆ witness](Certificates/E6Obstruction.lean) · [Source catalogue](https://github.com/BruceWestbury/cubic-jordan/tree/3d802b96e56b17ec903587f94c65c0a1d4967aa8)
