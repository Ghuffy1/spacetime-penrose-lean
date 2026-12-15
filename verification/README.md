# Verification of the spacetime Penrose inequality

[Proof at `d39e85b9`](https://github.com/Ghuffy1/spacetime-penrose-lean/tree/d39e85b975dc80da6053871289b00781d0e7ae39) · [MathDB 405787](https://mathdb.com/p/kc8debc7c193/spacetime-penrose-inequality) · [JSP-001037](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/mathdb-pilot.json#L606-L622) · [Paper](https://doi.org/10.5281/zenodo.24322453) · [Prior work](PriorWork.md)

**Author verification record, 15 December 2026 UTC.** The team checked proof commit `d39e85b975dc80da6053871289b00781d0e7ae39` on `main`. This branch adds only the `verification/` directory. Its supplemental modules import the proof in a separate check. The proof builds without them. The checks and the statement comparison are the authors' work with extensive [AI assistance](../AUTHORS.md). MathDB and the prize team make their own decisions about coverage, correctness, dates and credit.

## Result and scope

For smooth connected three-dimensional initial data, take the compact boundary into account in the completeness assumption. Impose the stated asymptotic decay, integrable constraint densities and the dominant energy condition. A boundary component can be marginal with either sign, independently. Use the infimum of area over smooth closed enclosures of the **whole** boundary.

The Lean result gives the ADM flux limits, $E\geq\lVert P\rVert$ and

$$
m=\sqrt{E^2-\lVert P\rVert^2}\ \geq\ \sqrt{A_{\min}/(16\pi)}.
$$

With the outermostness assumption, equality realizes the original data in Schwarzschild spacetime. The embedding induces both $g$ and $k$ up to the boundary. The positive-mass case uses regular horizon coordinates. The zero-mass target is Minkowski spacetime.

| Question for review | What the formalization covers |
| --- | --- |
| Which problem? | The [nonempty-horizon declaration](../Proof/Penrose.lean#L59-L73) treats the JSP horizon case with general $k$. It needs no separate end-count hypothesis. The [two other declarations](../Proof/Penrose.lean#L25-L57) cover both sign readings of outermostness and allow empty boundary on a genuinely one-ended exterior. |
| Which equality case? | The [stronger result](../Proof/Horizon.lean#L38-L82) proves the bound before outermostness enters. At positive equality it derives the connected round boundary of radius $2m$ and attainment of the infimum. See [induced tensors](../docs/Rigidity.md). |
| What if the input manifold can be disconnected? | The [examples](../Proof/Sharpness.lean#L18-L86) attain $m=2$ and $A_{\min}=64\pi$. Adding a disjoint flat three-torus preserves the hypotheses and numbers under this reading. The added component obstructs spacelike immersion. Universal whole-manifold rigidity then fails. |
| Where do the analytic estimates enter? | The [joint bound](../Proof/FullPathPair.lean#L35-L55) supplies a strict height margin and a common first-derivative bound across the homotopy and solutions on each fixed regularized truncation. That derivative constant may depend on the truncation and regularization. [Local bounds](../Proof/JSPPenrose/ExhaustionFirstBounds.lean) handle the limiting argument. Neither estimate is an input to the Penrose theorem. |

Start with the [statement comparison](../STATEMENT.md), [fluxes](../docs/InitialData.md), [surfaces](../docs/Area.md) and [formal proof guide](../PROOF.md). The [paper](../manuscript/README.md), Theorem 1.1 on pp. 1–2, gives the corresponding mathematical submission. The Lean proof uses different constructions in parts of the argument. The kernel checks apply to the formal derivation. They do not validate every step or citation in the paper.

## What ran

| Check | Evidence |
| --- | --- |
| Proof source | [Version and dependencies](results.json) give the Git tree, Lean release, Lake version and all nine package revisions. [Lockfile](../lake-manifest.json) · [toolchain](../lean-toolchain) |
| Two clean Linux builds | Both compiled 5,628 proof modules. [First log](logs/build-1.log) · [Second log](logs/build-2.log). The second started without cached package build objects. Each build printed 3,495 warnings and completed successfully. |
| Six entry points | [Verify.lean](../Verify.lean) printed [the theorem types and transitive axioms](logs/Verify.log). Both builds produced byte-identical output. |
| Two rounds of 37 named checks | [Target map](targets.json) · [Axiom output](logs/axioms.log). Each round passed 113 commands, including version checks. Sixteen targets are in the original project. The other 21 use the [separate comparison modules](harness). |
| Replay | A [fresh kernel environment](logs/fresh.log) replayed the import closure of `JSPPenrose.FirstOrderAudit`. Process results and elapsed timestamps appear in the [run record](results.json). |
| Comparison against a separately compiled specification | Ten named comparison theorems were checked twice with Lean's paranoid kernel, lean4lean, nanoda, con-leche, con-ron and Lean's default kernel. [First export](logs/kernels-1.log) · [Second export](logs/kernels-2.log). These checks share the formal specification. They do not constitute six independent mathematical reviews. |

All 37 inspected declarations depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The logs for the two builds, entry points, replay and kernels are unedited. The named-axiom log extracts the final dependency lines, normalizing whitespace. [Results](results.json) summarizes the original records, including their command lines and hashes. Paths such as `/audit` in those records belonged to the original isolated runs. The export streams and experimental controls are outside this distribution.

**Auxiliary checker limitation.** Two invocations of `leanchecker --verbose Bounds Achieved` terminated with signal 11. A small two-module control importing Lean and proving `True` reproduced the crash. Each real module passed separately, as did a [fresh replay of their combined import](logs/estimates.log). The cause remains undetermined. Neither auxiliary test module is a dependency of the submitted proof. See the [process outcomes](auxiliary.json).

## Reproduce the proof

Use Git, Elan and the pinned Lean release. These commands are for a fresh checkout with access to the pinned packages. Reserve disk and memory for a large Mathlib build. The optional `lake exe cache get` fetches dependency artifacts. The proof itself builds from source.

```sh
set -eu
git clone --branch main https://github.com/Ghuffy1/spacetime-penrose-lean.git
cd spacetime-penrose-lean
git checkout --detach d39e85b975dc80da6053871289b00781d0e7ae39
git fsck --strict --full
test -z "$(git status --porcelain)"
export LEAN_NUM_THREADS=3
lake env lean --version
lake --no-ansi build
lake env lean Verify.lean
test -z "$(git status --porcelain)"
```

Compare the full output with [Verify.log](logs/Verify.log). Inspect the hypotheses as well as the axiom lists. The six declarations are indexed in the [proof README](../README.md#theorem-index).

## Reproduce the additional axiom checks

From the same checkout, inspect the [driver](check.py) and [Lean queries](Check.lean). Use Python 3.10 or newer. The commands below extract the additional files from the verification branch, verify their hashes on Linux and run all 37 axiom queries. To pin this step, replace `origin/verification` with the verification commit from the review request.

```sh
git restore --source=origin/verification --worktree -- verification
(cd verification && sha256sum -c SHA256SUMS)
lake env python3 -B verification/check.py
```

The [Windows run](logs/Windows.log) of this driver reused a local build of the pinned proof and compiled all 12 supplemental modules afresh. It passed 37 of 37 checks.

The driver checks the proof sources, dependency revisions and Lean version, compiles the 12 comparison modules in a temporary directory under `.lake` and tests the exact declaration names and axiom sets. It needs the completed proof build. On Windows use `python` in place of `python3` if appropriate. This short check omits the multi-kernel export comparison. The files added by `git restore` are intentionally outside the proof commit.
