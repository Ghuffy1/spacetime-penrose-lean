# Sources and licenses

## Lean sources included in this repository

The source inventories record SHA-256 hashes of the upstream files and the files in this checkout. Each path in a local record is relative to the repository root. Each upstream path is relative to the cited revision. The ordinary Lake dependencies are pinned separately in [lake-manifest.json](lake-manifest.json).

| Library | Material used | Notices and file records |
| --- | --- | --- |
| [EllipticPDE](https://github.com/alejandro-soto-franco/EllipticPDE/tree/c47acceaf985f59e1cf3257ffea077a73ea99dae) by Alejandro Soto Franco | Sobolev spaces, weak forms, compactness, elliptic estimates and fixed point arguments. Of 103 modules under [EllipticPdes](Proof/EllipticPdes), 98 are unchanged and five adapted. Seventeen other modules under `JSPPenrose` contain adaptations or reuse arguments. | [File record](third_party/elliptic-pde/UPSTREAM.json), [local changes](third_party/elliptic-pde/port-manifest.json), [Apache 2.0](third_party/elliptic-pde/LICENSE) |
| [Fixed point theorems](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c) by harfe | Five [Brouwer modules](Proof/EllipticPdes/Brouwer) included in the EllipticPDE count above. These files match the pinned EllipticPDE blobs. Their headers give the earlier source and its namespace changes. | [MIT](third_party/elliptic-pde/LICENSE-fixed-point-theorems) |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/9f43ade06282c2bb5b67fcacc22d93e6c5bb34a7) by the contributors named in its source headers | [343 modules](Proof/TauCeti), including Sobolev and Euclidean regularity results. The only modified file is [Trace/OpNorm](Proof/TauCeti/Analysis/InnerProductSpace/Trace/OpNorm.lean), where the PID import and a trace identity have been adjusted for the pinned mathlib. | [File record](third_party/tau-ceti/UPSTREAM.json), [Apache 2.0](third_party/tau-ceti/LICENSE) |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/e1545ebed97594477bbd88b2fe948ffce56e5af2) | The Lake dependency supplies the general mathematical library. Three local modules adapt Sébastien Gouëzel's Riemannian length and chart estimates. | [File record](third_party/mathlib/UPSTREAM.json), [Apache 2.0](third_party/mathlib/LICENSE) |

The original attribution headers remain in the source files. Names of people and AI tools in third-party headers describe the upstream authorship recorded there. The project team is listed separately in [AUTHORS.md](AUTHORS.md).

## Mathematical sources

The [included manuscript](manuscript/spacetime-penrose-mixed-horizons.pdf) is the unchanged paper by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer. It is attributed and licensed in the [manuscript record](manuscript/README.md).

The formal argument draws on the mathematical work cited in that paper, in particular OpenAI's [Spacetime Penrose inequalities, enclosing area, charge, and rigidity](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Spacetime-Penrose-inequalities-enclosing-area-charge-and-rigidity-October-5-2026/paper.pdf). The preprint is an external mathematical reference. No theorem in this repository is justified in Lean by citing a paper as an axiom.
