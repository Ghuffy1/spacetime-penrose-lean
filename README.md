# The spacetime Penrose inequality for mixed marginal horizons

Lean 4 formalization for [JSP-001037](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-1001-1022.md#JSP-001037) and [MathDB 405787](https://mathdb.com/p/kc8debc7c193/spacetime-penrose-inequality).

## Result

On connected, smooth, complete initial data with a single asymptotically flat end, integrable constraints, the dominant energy condition and compact outermost marginal boundary, the ADM energy and momentum exist and satisfy

$$
E\geq \lVert P\rVert,\qquad
m=\sqrt{E^2-\lVert P\rVert^2}\ \geq\ \sqrt{\frac{A_{\min}}{16\pi}}.
$$

The infimum defining $A_{\min}$ runs over smooth closed surfaces enclosing the boundary. Each boundary component may have either marginal sign. Equality gives a proper smooth spacelike embedding of the **original** manifold with its prescribed metric and second fundamental form in Schwarzschild spacetime of mass $m$. For $m=0$ the target is Minkowski spacetime. The proof allows an empty boundary.

**Scope matters.** The ordinary connected exterior interpretation is the principal theorem. If disjoint compact components are allowed, a vacuum example with one end and a nonempty outermost horizon disproves the resulting whole-manifold rigidity statement. The [statement guide](STATEMENT.md) separates these readings and explains the end convention in the empty-boundary case.

## Reproduce the proof

Use Git, [Elan](https://github.com/leanprover/elan) and the pinned [toolchain](lean-toolchain). Run these commands from a fresh checkout on branch `main` at the commit being reviewed. The first build requires access to the dependencies or a prepared local copy.

```sh
git rev-parse HEAD
git status --porcelain
lake --version
lake env lean --version
lake exe cache get
lake build
lake env lean Submission.lean
lake env lean Verify.lean
git status --porcelain
```

The cache command is optional. It fetches mathlib build artifacts. The project proofs build from source. Keep [lake-manifest.json](lake-manifest.json) unchanged. The toolchain is `leanprover/lean4:v4.36.0-rc2`, and mathlib is pinned at [e1545ebed97594477bbd88b2fe948ffce56e5af2](https://github.com/leanprover-community/mathlib4/tree/e1545ebed97594477bbd88b2fe948ffce56e5af2). The [Lake configuration](lakefile.toml) uses `Proof/` as the source root. The three default modules cover the proof and the examples. This is a large build. To limit simultaneous work, set `LEAN_NUM_THREADS` in the shell before running Lake.

[Submission.lean](Submission.lean) proves `JSPPenrose.mathdb_405787` for either interpretation of outermostness. It imports the built project and prints its theorem type and axiom dependencies. It uses the definitions in this repository. Any proposed benchmark statement with other definitions or a different toolchain needs a separate comparison.

[Verify.lean](Verify.lean) imports the three modules and prints the full theorem types and transitive axiom dependencies. The expected axiom set for each is `propext`, `Classical.choice` and `Quot.sound`. Check the exit status of each command and inspect the printed assumptions. An axiom check by itself cannot establish correspondence with the mathematical question.

The [author verification record](https://github.com/Ghuffy1/spacetime-penrose-lean/blob/01ea86a5db4a9570cacaf2c9c980e9106d5737f5/verification/README.md) covers the [original proof commit](https://github.com/Ghuffy1/spacetime-penrose-lean/tree/d39e85b975dc80da6053871289b00781d0e7ae39). The sources under `Proof/`, dependency pins, build configuration and `Verify.lean` are unchanged. To reproduce the historical supplemental checks, use a separate checkout of `d39e85b975dc80da6053871289b00781d0e7ae39` and the verification files at `01ea86a5db4a9570cacaf2c9c980e9106d5737f5`. The supplemental driver checks that exact source revision. The command above for `Submission.lean` checks the added entry point on the current revision.

## Theorem index

All names below belong to the namespace `JSPPenrose`.

| Declaration | What to check |
| --- | --- |
| [spacetime_penrose](Proof/Penrose.lean#L25-L42) | Main inequality, causality and rigidity, with outermostness tested component by component |
| [spacetime_penrose_global_sign](Proof/Penrose.lean#L44-L57) | Same conclusion when a forbidden enclosing surface must use a single sign |
| [spacetime_penrose_with_horizon](Proof/Penrose.lean#L59-L73) | Nonempty boundary, strict timelikeness and positive-mass rigidity, with no separate end-count assumption |
| [spacetime_penrose_marginal](Proof/Horizon.lean#L38-L82) | Inequality without outermostness, plus rigidity and a round equality horizon under a weaker exclusion |
| [spacetime_penrose_sharp](Proof/Sharpness.lean#L18-L38) | A connected vacuum example attaining the constant, with $m=2$ and $A_{\min}=64\pi$ |
| [spacetime_penrose_disconnected](Proof/Sharpness.lean#L45-L86) | A one-ended counterexample to rigidity if the manifold may include disjoint closed components |

## Reading the argument

* [Statement and hypotheses](STATEMENT.md) with detailed checks of [initial data and charges](docs/InitialData.md), [areas and signs](docs/Area.md) and [both induced tensors](docs/Rigidity.md)
* [Guide to the formal proof](PROOF.md) and [relation to earlier work](docs/RelatedWork.md)
* [Corresponding paper](manuscript/spacetime-penrose-mixed-horizons.pdf) with [version, citation and license](manuscript/README.md) and [notes on the manuscript and formal argument](docs/ManuscriptNotes.md)
* [Contributors and assistance](AUTHORS.md), [citation metadata](CITATION.cff), [terms](LICENSE) and [third-party sources](THIRD_PARTY.md)
