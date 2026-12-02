# Trivalent graph certificates

The referee supplement for Bruce Westbury’s *Cubic Jordan algebras are not a series* gives complete Lean certificates for the F₄ obstruction (Theorem 3.3) and the E₆ obstruction (Theorem 4.3). [Paper](https://arxiv.org/abs/2606.23555)

## Verify the two theorems

Use the archive `lean-obstructions-referee.zip` accompanying the revision. Extract it and run the following command from its `lean-obstructions` directory with Lean **4.30.0**, Lake, Python 3.8 or later, `tar` and a native compiler/linker.

```sh
python3 verify.py
```

The last line is `PASS: all verification complete.` The archive contains the source, certificate data, pinned dependency sources and a README with the two polynomial identities.

| Paper result | Witness | Lean theorem in the archive |
| --- | --- | --- |
| Theorem 3.3, F₄ | Source 89 at t = 16, with six supporting sources | `F4.scalarObstruction` |
| Theorem 4.3, E₆ | Source 254 at t = 22, with source 253 and five smaller sources | `E6Replay.scalarObstruction` |

The source graphs, local rules, sites and weights are inputs. Lean checks graph substitutions, relabellings, circle factors and polynomial arithmetic, deriving the stated multiple of the empty diagram. The E₆ calculation retains orientations. Each closed theorem uses one compiler-trusted `native_decide` check. The certificates require neither tabulated evaluations nor confluence.

The certificate code is fixed at `64e5475bfb1b69cd1f5e3fbdfa253ca4b0abf9b5`. The public `main` branch contains the earlier checker and an F₄ example at t = 10. The command above runs the two theorem checks in the referee supplement.
