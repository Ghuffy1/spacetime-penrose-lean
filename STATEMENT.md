# Statement and scope

The [JSP entry](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-1001-1022.md#JSP-001037) points to [MathDB 405787](https://mathdb.com/p/405787/prove-the-penrose-inequality-or-present-a-counterexample), now [Spacetime Penrose inequality](https://mathdb.com/p/kc8debc7c193/spacetime-penrose-inequality). The question asks for the inequality together with the necessity of the Schwarzschild equality case, or for a counterexample meeting the hypotheses. It does not ask for a converse characterizing every Schwarzschild slice.

## Reading of the hypotheses

The main result concerns **connected** smooth initial data with **one end**, as in [Theorem 1.1 of the paper](manuscript/spacetime-penrose-mixed-horizons.pdf). The public formulation does not explicitly name connectedness. A single end by itself allows disjoint compact components. The distinction changes the truth of rigidity. Both readings have a Lean result, given below.

Let $M$ be a smooth Hausdorff three-manifold with compact boundary, possibly empty. Let $g$ be a smooth complete Riemannian metric and $k$ a smooth symmetric covariant two-tensor. Completeness includes the boundary. Put

$$
\tau=\operatorname{tr}_g k,\qquad
\mu=\tfrac12(R_g+\tau^2-\lVert k\rVert_g^2),\qquad
J=\operatorname{div}_g(k-\tau g).
$$

Assume $\mu\ge \lVert J\rVert_g$ everywhere and both $\mu$ and $\lVert J\rVert_g$ are integrable for the volume of $g$. Outside a compact core containing the boundary, choose a diffeomorphism to $\lVert x\rVert>r_0$ in Euclidean three-space. For some real $q>1/2$ require

$$
g_{ij}-\delta_{ij}=O_2(r^{-q}),\qquad k_{ij}=O_1(r^{-q-1}).
$$

Each derivative costs one further power of $r^{-1}$. For the unit normal toward the end, put $\theta_\pm=H\pm\operatorname{tr}_\Sigma k$. On every component $C$ of the boundary, one of these functions vanishes identically on $C$. The sign may depend on $C$.

A forbidden enclosure is nonempty, smooth, closed, strictly interior, and encloses the boundary. The two readings of the weak sign test are

* for every component of the enclosure there exists a sign with $\theta_s\le0$ on that component, or
* there exists a single sign with $\theta_s\le0$ on the whole enclosure.

In each case outermostness says that **no** such enclosure exists. The second absence hypothesis is weaker. The two corresponding theorems have the same conclusion. Neither imposes a common sign on the given boundary. For the numerical inequality both absence hypotheses can be omitted.

## Result on the connected exterior

For every such dataset and admissible chart, the following limits exist. Here $\nu=x/r$, $dS$ is Euclidean area and repeated indices are summed.

$$
E=\lim_{r\to\infty}\frac{1}{16\pi}\int_{S_r}
(\partial_j g_{ij}-\partial_i g_{jj})\nu^i\,dS,\qquad
P_i=\lim_{r\to\infty}\frac{1}{8\pi}\int_{S_r}
(k_{ij}-\tau g_{ij})\nu^j\,dS .
$$

Define $A_{\min}$ as the infimum of area in $g$ over closed smooth embedded surfaces separating the boundary from the end. The class allows contact with the boundary, disconnected competitors and the boundary itself. Removing contact does not change the infimum. For empty boundary $A_{\min}=0$.

For **every** pair of charges with the displayed limits,

$$
E\ge\lVert P\rVert,\qquad
m=\sqrt{E^2-\lVert P\rVert^2}\ge\sqrt{A_{\min}/(16\pi)} .
$$

If equality holds, a smooth proper spacelike embedding of $M$ induces both $g$ and $k$. At positive mass it lands in the Schwarzschild exterior with its horizon in Kruskal coordinates. At zero mass the realization is a global graph in Minkowski spacetime. For nonempty boundary the conclusion includes $E>\lVert P\rVert$. The area is an infimum throughout the inequality. Identification with boundary area is a consequence in the positive-mass equality case.

### Correspondence with Lean

The declarations are in the namespace `JSPPenrose`. The linked notes trace the contractions, normalizations, coordinate formulas and implications down to the definitions.

| Mathematical item | Formal treatment |
| --- | --- |
| Arbitrary smooth data and chart | [GlobalInitialData](Proof/JSPPenrose/GlobalInitialData.lean#L30-L49) and [end chart](Proof/JSPPenrose/GlobalInitialData.lean#L237-L248) supply `SmoothInitialData` and `AsymptoticEnd`. The [main signature](Proof/Penrose.lean#L25-L42) quantifies over these objects in every universe. |
| Completeness, constraints, dominant energy, decay, fluxes | [Initial data and ADM audit](docs/InitialData.md) checks the length distance, curvature convention, full metric trace, dual norm, volume, derivative orders, sphere measures and constants. `Nonempty (ADMCharges …)` is a conclusion. |
| Marginality, both outermost tests and area | [Area and signs audit](docs/Area.md) checks the surface class, enclosure, boundary contact, orientation toward the end and sign quantifiers. Compare [componentwise](Proof/Penrose.lean#L30-L42) and [uniform](Proof/Penrose.lean#L46-L57) outermostness. |
| Mass inequality and equality implication | [Penrose](Proof/Penrose.lean#L30-L73) proves causality before using the real square root. [Rigidity audit](docs/Rigidity.md) checks the two realizations, including the metric and second fundamental form on the full tangent space up to the boundary. |
| Strengthening | [Horizon](Proof/Horizon.lean#L38-L82) needs no outermostness for the inequality. For rigidity it suffices to exclude a [connected interior enclosing cut with both expansions zero](Proof/JSPPenrose/AMOuterDoubleEnclosure.lean#L22-L30). At positive mass the entire boundary is connected, has area $A_{\min}$ and is isometric via angular projection to the round sphere of radius $2m$. |
| Sharpness and the disconnected reading | [Sharpness](Proof/Sharpness.lean#L18-L86) exhibits equality on connected vacuum data and the obstruction on disconnected vacuum data. |

### End convention and other limits of scope

[HasOneEnd](Proof/JSPPenrose/AMOuterSingleEnd.lean#L14-L22) uses compact exhaustion. Given the connectedness and decay above, it is [equivalent to nonemptiness of the compact core](Proof/JSPPenrose/AMOuterOneEnd.lean#L21-L48). With nonempty boundary this follows from the very definition of the chart. [The horizon theorem](Proof/Penrose.lean#L61-L73) therefore includes no additional end assumption. With empty boundary, a literal permission to use an empty compact core would allow a chart on all of $M$ with a second escaping direction as $r\downarrow r_0$. The connected theorem does not cover that two-ended interpretation. It uses smooth tensors and the classical smooth surface class. No orientability, time symmetry, maximality, strict dominant energy, prior timelikeness, connected horizon, area minimization or existence of an attaining competitor is assumed.

## If disjoint closed components are allowed

Take the isotropic exterior $\{x\in\mathbb R^3:\lVert x\rVert\ge1\}$ with $g=(1+1/r)^4\delta$ and $k=0$. Then $E=m=2$, $P=0$ and $A_{\min}=64\pi$. Adjoin a disjoint compact flat three-torus with $k=0$. Both components are vacuum, the boundary and end are unchanged, and the same equality holds. The two examples and their outermost properties are [proved in Lean](Proof/Sharpness.lean).

On the torus the first null coordinate $U$ of any hypothetical spacelike immersion attains an extremum. At that point $dU=0$. The angular differential into the tangent plane of $S^2$ has a nontrivial kernel, since its domain has dimension three. In any such nonzero direction the Kruskal squared length $-b\,dU\,dV+r^2\lVert d\omega\rVert^2$ vanishes, contradicting positivity. [The obstruction](Proof/Sharpness.lean#L41-L86) even allows arbitrary coefficients and any Kruskal region. This example addresses only the interpretation permitting extra closed components. It leaves the connected theorem intact.
