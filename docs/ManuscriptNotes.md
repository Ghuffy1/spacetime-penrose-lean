# Reader’s notes on the mixed-horizon manuscript

These notes accompany [the original 20-page preprint](../manuscript/spacetime-penrose-mixed-horizons.pdf) by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer, [Zenodo 24322453](https://doi.org/10.5281/zenodo.24322453), 17 November 2026. The page numbers below refer to that version. The paper presents a proof candidate. The Lean project gives a separate proof of the conclusions described below. Its declarations do not certify every auxiliary assertion or citation in the paper.

## What Theorem 1.1 proves if the argument is accepted

The distinction between the **given boundary** and a **competing enclosure** matters twice. On each given component one fixes a sign that makes its expansion zero. The signs can differ. For the inequality, take the infimum of the areas of smooth closed enclosures, even if the original boundary does not attain it. At equality, an interior enclosure with both expansions zero would defeat the selection argument. Either interpretation of the outermost condition in [MathDB 405787](https://mathdb.com/p/kc8debc7c193/spacetime-penrose-inequality) rules out such an enclosure.

On pp. 1–2 the data are smooth and connected with one asymptotically flat end. The decay, constraint integrability, dominant energy condition, orientation of the normal and topology of enclosures are detailed in the [statement guide](../STATEMENT.md). The [main entry point](../Submission.lean) uses this connected, one-ended setting. The [nonempty-boundary theorem](../Proof/Penrose.lean#L59-L73) needs no separate end-count premise. When the boundary is empty the connected theorem uses a genuine single end, excluding another escaping direction at the inner edge of an exterior chart.

## A guide to the proof

| Pages | Mathematical step | Where to check the formal argument |
| --- | --- | --- |
| 2–3 | Compare full perimeter with the original smooth enclosing area. Recover the invariant mass after reducing the end. | [Surface class](../Proof/JSPPenrose/SmoothEnclosingSurface.lean), [interior approximation](../Proof/JSPPenrose/BoundaryAreaApproximation.lean) and [rest replacement](../Proof/JSPPenrose/RestReplacement.lean) |
| 3–7 | Search with the two signs, prepare collars and control the area through reflection. | [Paired searches](../Proof/JSPPenrose/GenericPair.lean) and [collar comparison](../Proof/JSPPenrose/PreparedCollarComparison.lean) |
| 7–13 | Continue the coupled equations on finite domains, pass to the limit, and obtain a Riemannian comparison. | [Estimates](../Proof/FullPathPair.lean#L35-L54), [existence](../Proof/JSPPenrose/PreparedCoupledExistence.lean), [limit](../Proof/JSPPenrose/PreparedClassicalDouble.lean) and [half inequality](../Proof/JSPPenrose/BrayHalfInequality.lean) |
| 13–15 | Select a minimizing enclosure at equality. Exclude an interior cut that would discard part of the original manifold. | [Cut selection](../Proof/JSPPenrose/CutSelected.lean) and [rigidity alternative](../Proof/JSPPenrose/AMOuterDoubleRigidity.lean) |
| 15–18 | Reconstruct the original data through the horizon. A metric comparison alone would leave the second fundamental form undetermined. | [Stationary realization](../Proof/JSPPenrose/StationaryRealization.lean), [original tensors](../Proof/JSPPenrose/KruskalOriginalRigidity.lean) and [metric and normal conventions](Rigidity.md) |
| 18–19 | Address orientability and the empty-boundary case. | The [entry theorems](../Proof/Penrose.lean) have no orientability premise. See also the [flat realization](../Proof/JSPPenrose/NullMinkowski.lean). |
| 19 | Test the need for connectedness in the rigidity conclusion. | [Sharpness and disconnected example](../Proof/Sharpness.lean) |

## Quantifiers in the continuation argument

In §4 the paper denotes the graph function by $f$ and the implicit height by $t$. The [joint estimate](../Proof/FullPathPair.lean#L35-L54) uses $F$ for the graph function. Write $H$ for its implicit height. At fixed preparation, profile, positive $\varepsilon$ and admissible penalty, choose a lower bound $b\in(-\varepsilon,0)$ before choosing the capillarity parameter $\tau>0$ and sufficiently large radii $R,T$. After fixing these and $0<\delta\le 1/8$, choose a bound $G$. For every regular solution on that truncation with $H\ge -\varepsilon$, throughout the closed homotopy one has

$$
H\ge b,\qquad \max\{|F|,|Z|,\|\nabla_D F\|,\|\nabla_D Z\|\}\le G.
$$

The margin $b+\varepsilon$ excludes contact with the floor. The constant $G$ may depend on the radii and regularization. [Local exhaustion bounds](../Proof/JSPPenrose/ExhaustionFirstBounds.lean) and the [height limit](../Proof/JSPPenrose/ExhaustionHeightLimit.lean) control the limit. The [existence theorem](../Proof/JSPPenrose/PreparedCoupledExistence.lean) is essential because an estimate quantified over possible solutions alone cannot produce one. The [proof guide](../PROOF.md) separates these uses.

## Equality and disconnected data

The [marginal theorem](../Proof/Horizon.lean#L38-L82) isolates the double-zero exclusion at equality. In the positive-mass branch it derives one round boundary sphere with radius $2m$ realizing the infimum. In the zero-mass branch the ambient space is Minkowski. The distinction between the derivative of the normal and the normal component of the ambient acceleration amounts to a sign by differentiation of orthogonality. Any comparison with a coordinate specification must keep the convention and time orientation explicit.

Proposition 8.1 adjoins a round three-sphere and uses the vacuum constraint obstruction. The formal example adjoins a flat three-torus with zero second fundamental form. At an extremum of a Kruskal null coordinate on that torus its differential vanishes. The angular differential has rank at most two on a three-dimensional tangent space. A nonzero vector in its kernel would have zero squared length, contrary to spacelikeness. This gives a vacuum obstruction even to immersion. Both examples concern the interpretation allowing additional closed components.

## Sources and priority

[Related work](RelatedWork.md) adds a distinct charged theorem to the references on p. 20. The earlier numerical bound overlaps this result. The comparison of rigidity hypotheses and of competing claims should accompany any assessment of novelty. The date of the preprint documents the manuscript only. Priority for a formal proof requires separate public evidence.
