# Related results and version history

This note supplements the [five papers discussed with the proof](../docs/RelatedWork.md). The priority question concerns the combined inequality and rigidity theorem for the data in [MathDB 405787](https://mathdb.com/p/kc8debc7c193/spacetime-penrose-inequality). Mathematical results and formal proofs have separate histories.

## Earlier numerical inequality

OpenAI, [The spacetime Penrose inequality with charge and original-data rigidity](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-spacetime-Penrose-inequality-with-charge-and-original-data-rigidity-October-5-2026/paper.pdf), Theorem 2.3 and the sentence after (2.10), p. 5, allow independent choices of weak expansion on the components in the oriented exterior setting. At zero electromagnetic fields the charge is zero. The upper bound on the area radius becomes $\sqrt{A_{\min}/(4\pi)}\leq 2m$, exactly the sharp numerical bound here. We claim no priority for the mixed-sign estimate by itself.

The equality argument in Definition 2.4 and Theorem 2.5, pp. 5–6, has a connected horizon realizing the minimizing area. Determining this from the hypotheses matters when an input horizon can have several components or a minimizing enclosure could leave part of it behind. [The Lean theorem](../Proof/Horizon.lean#L38-L82) derives a connected round boundary realizing the area at positive equality. The [formal proof guide](../PROOF.md) explains the derivation.

Theorem 10.2 of [Spacetime Penrose inequalities, enclosing area, charge, and rigidity](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Spacetime-Penrose-inequalities-enclosing-area-charge-and-rigidity-October-5-2026/paper.pdf), pp. 63–64, treats a finite-component case under additional sign, ambient, area and trapping assumptions. Compare the initial boundary and admissible enclosures carefully.

## The submitted versions

Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer, [The spacetime Penrose inequality for mixed marginal horizons](https://doi.org/10.5281/zenodo.24322453), 17 November 2026, Theorem 1.1, pp. 1–2. The [version record](https://zenodo.org/records/24322453) and [DOI registration](https://api.datacite.org/dois/10.5281/zenodo.24322453) identify the corresponding [unchanged PDF](../manuscript/spacetime-penrose-mixed-horizons.pdf). The [file and license record](../manuscript/README.md) specifies the version and hashes.

The [Lean proof](https://github.com/Ghuffy1/spacetime-penrose-lean/tree/d39e85b975dc80da6053871289b00781d0e7ae39) has its own publication history. The date of the paper, an author timestamp in Git and a local verification date do not establish when the formalization became public. Reviewers should check independent public evidence separately for each contribution.

## Other work to compare

* [The fixed-filling project, revision 191](https://github.com/cosmosgeek0/Penrose/tree/322b3955129943f50c68d2284d68d9009fe3bb5c), proposes a solution covering the combined problem. Its [scope note](https://github.com/cosmosgeek0/Penrose/blob/322b3955129943f50c68d2284d68d9009fe3bb5c/README.md#L36-L38) describes the remaining assumptions in that formalization. The [final formal declaration](https://github.com/cosmosgeek0/Penrose/blob/322b3955129943f50c68d2284d68d9009fe3bb5c/PenroseEstimates.lean#L100321-L100409) takes additional data. The validity and priority of the mathematical manuscript require independent assessment.
* [OpenAI's family 260 guide](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/260.md#L7-L13) explains where that project uses an asymptotically flat comparison as input.
* [MathDB Lean proposal 12](https://github.com/mathdb-lean/problems/pull/12) is a proposed benchmark formulation with a specific model of the exterior. The submission uses the general manifold formulation, the original hypotheses and its own pinned Lean version. This verification makes no assertion of compatibility with a different benchmark environment.

These references identify overlap and scope questions. They do not establish a decision on priority, authorship or a prize.
