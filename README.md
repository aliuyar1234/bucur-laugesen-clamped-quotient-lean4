> **Preprint DOI:** [10.5281/zenodo.25418350](https://doi.org/10.5281/zenodo.25418350) · **PDF:** [PAPER.pdf](PAPER.pdf) · **Web page:** https://aliuyar.dev/math/clamped-quotient-ellipsoid/

# The ball need not minimize the clamped quotient

This is a counterexample to [Bucur and Laugesen, Conjecture 3](https://arxiv.org/html/2610.29840v1), using the test space of their Lemma 6, equation (8). The proof is in [PAPER.tex](PAPER.tex). Independent human review is pending.

In dimension three, take the unit ball and the ellipsoid with semiaxes $a,a,a^{-2}$, where $a=1+1/3{,}600{,}000$. They have the same volume. For each $3-10^{-300}\le p<3$, some $\delta_p>0$ satisfies

$$
\Gamma_{p,q}(\text{ellipsoid}) < \Gamma_{p,q}(\text{ball}) \qquad (1\le q<1+\delta_p).
$$

Thus $p=3-10^{-300}$ and $q=1$ give an explicit pair, with $1/q<1/p+2/3$. The exponent is an exact real number. Rounding it to 3 would put the example outside the conjecture.

## Check the statement first

[Check.lean](Check.lean) defines `Check.clamped` directly using mathlib's Laplacian, `lpNorm`, volume restricted to the domain and `sInf`. Its tests are nonzero smooth real functions on Euclidean space with compact closed support contained in the domain, equivalently the smooth zero extensions. `Check.result` states the volume equality, admissibility and strict comparison without using any auxiliary kernel, energy or domain definitions. Coordinate `2` in `Fin 3` is the third coordinate.

The library computes both norms on all of space. `agrees` checks that this changes neither norm, since differentiation does not enlarge support. `Dipole.Newton.counterexample` gives the endpoint $q=1$ and `Dipole.Newton.disproof` negates the universal inequality even on the subfamily $n=3$, $1<p,q<\infty$.

## Reproduce the checks

From this directory, with Git and [Elan](https://lean-lang.org/install/) installed, run:

```sh
lake exe cache get Dipole.lean
lake build
lake env lean -DwarningAsError=true Check.lean
```

`lean-toolchain` pins Lean 4.37.0. The manifest pins mathlib v4.37.0 at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The last command prints the definition, the precise conclusion and the axioms. Only `propext`, `Classical.choice` and `Quot.sound` should appear.

For the kernel replays, run `bash verify.sh` after fetching the cache. The script builds the project, checks the reader's statement, replays all 33 project modules with `leanchecker`, then exports `Check.result`, `Dipole.Newton.disproof` and `Dipole.Newton.counterexample` with their transitive dependencies. Lean4Lean, `leanchecker-paranoid` and Nanoda read the same export. [nanoda.json](nanoda.json) permits just the three axioms above.

On the pinned versions, Lean4Lean reported 51,850 declarations, `leanchecker-paranoid` accepted the export and Nanoda reported 53,916 declarations with no errors. These counts include dependencies. To typeset the paper, run `tectonic PAPER.tex` or use a standard LaTeX installation.

## Where to inspect the comparison

| Step in the manuscript | Lean entry points |
| --- | --- |
| §2: Newton representation, dipole scaling and one-sided cross bound | [Green](Dipole/Green.lean), [Normalization](Dipole/Normalization.lean), [Kernel](Dipole/Kernel.lean) |
| §§3–4: turn the two signs of the Laplacian into probability measures with matching moments | [Laws](Dipole/Laws.lean), [Exterior](Dipole/Exterior.lean), [Directions](Dipole/Directions.lean) |
| §3: bounded directional witness with a zero at the first center | [Weight](Dipole/Weight.lean), [Median](Dipole/Median.lean), [FirstOrder](Dipole/FirstOrder.lean) |
| §4: linearize, concentrate, and compare with at most four poles | [Source](Dipole/Source.lean), [Moments](Dipole/Moments.lean), [Ball](Dipole/Ball.lean), [Potential](Dipole/Potential.lean) |
| §5: equal volume, strict containment, smooth truncation and plane integral | [Ellipsoid](Dipole/Ellipsoid.lean), [Cut](Dipole/Cut.lean), [Truncate](Dipole/Truncate.lean), [Slice](Dipole/Slice.lean), [Plane](Dipole/Plane.lean) |
| §6: retained energy, a single strict test, the infima and persistence for larger $q$ | [Energy](Dipole/Energy.lean), [Comparison](Dipole/Comparison.lean), [Quotient](Dipole/Quotient.lean), [Dipole](Dipole.lean) |

Two distinctions matter for review. The moment bound applies to the **original measures**; the four-pole replacement only bounds a linear functional. The ellipsoid construction produces **smooth compactly supported tests** before taking the limit. No existence of an optimizer or density claim at $q=1$ is needed. The formal proof uses the exterior Newton potential to establish the Poisson moments and direct finite differences for the directional estimate. It does not formalize a separate equivalence with Sobolev completions or the optional observation about complex tests.

## Related results

[Bucur and Laugesen's companion paper](https://arxiv.org/abs/2610.29783) considers a paired Dirichlet comparison with mean-zero data. Its failure would not by itself compare the two clamped infima. The results of [Dai, Sun and Zhang](https://arxiv.org/abs/2612.19965) and [S. Zhang](https://doi.org/10.5281/zenodo.25223605) concern the quadratic case. [Z. He's compliance claim](https://doi.org/10.5281/zenodo.24797578) concerns $(p,q)=(1,2)$. These specific results do not settle the question treated here. No priority claim is made.
