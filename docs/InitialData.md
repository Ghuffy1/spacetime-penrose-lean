# Initial data, constraints and ADM charges

On a smooth connected exterior with one end, the hypotheses and fluxes in [Penrose 25–42](../Proof/Penrose.lean#L25-L42) match [MathDB kc8debc7c193](https://mathdb.com/p/kc8debc7c193/spacetime-penrose-inequality). The theorem proves existence and causality of the ADM charges. The scope depends on connectedness, the end count when the boundary is empty and smoothness of both tensors.

## Manifold, metric and end

Mathlib links use the revision pinned in [lake-manifest.json](../lake-manifest.json#L1-L12).

The model is the closed half-space $x_0\ge0$ in $\mathbb R^3$, with full three-dimensional tangent spaces even on the boundary. The manifold is Hausdorff. The compact core and Euclidean chart supply second countability. No orientation is assumed ([Mathlib Real 200–205](https://github.com/leanprover-community/mathlib4/blob/e1545ebed97594477bbd88b2fe948ffce56e5af2/Mathlib/Geometry/Manifold/Instances/Real.lean#L200-L205), [GlobalInitialData 30–49](../Proof/JSPPenrose/GlobalInitialData.lean#L30-L49), [IntrinsicVolume 97–122](../Proof/JSPPenrose/IntrinsicVolume.lean#L97-L122)).

$g$ and $k$ are smooth sections of the bundle of bilinear forms, both symmetric, with $g$ positive definite. The requirement that each tangent unit ball be bounded is automatic in finite dimension and imposes no uniform bound across points ([Mathlib Riemannian 245–252](https://github.com/leanprover-community/mathlib4/blob/e1545ebed97594477bbd88b2fe948ffce56e5af2/Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean#L245-L252)). This takes “metric” and “tensor” in their usual smooth sense. Lower regularity data are outside the theorem. Completeness uses the infimum of $g$-lengths of $C^1$ paths in $M$, with boundary points included ([GlobalInitialData 95–104](../Proof/JSPPenrose/GlobalInitialData.lean#L95-L104), [GlobalInitialData 115–133](../Proof/JSPPenrose/GlobalInitialData.lean#L115-L133), [Mathlib PathELength 205–215](https://github.com/leanprover-community/mathlib4/blob/e1545ebed97594477bbd88b2fe948ffce56e5af2/Mathlib/Geometry/Manifold/Riemannian/PathELength.lean#L205-L215)).

The end chart is a diffeomorphism $M\setminus K\to\{r>r_0\}$ with $K$ compact, $\partial M\subseteq K$ and $r_0>0$ ([GlobalInitialData 237–248](../Proof/JSPPenrose/GlobalInitialData.lean#L237-L248)). On connected data with the stated decay, the compact-exhaustion condition **HasOneEnd** is equivalent to $K\ne\varnothing$. This follows automatically for nonempty boundary ([AMOuterSingleEnd 14–22](../Proof/JSPPenrose/AMOuterSingleEnd.lean#L14-L22), [AMOuterOneEnd 21–41](../Proof/JSPPenrose/AMOuterOneEnd.lean#L21-L41), [Penrose 59–72](../Proof/Penrose.lean#L59-L72)). Taken literally, “outside a compact set” could allow $K=\varnothing$, in which case $r\downarrow r_0$ gives a second end. MathDB also leaves connectedness implicit. The main theorem concerns a single end on a connected manifold. The [second example](../Proof/Sharpness.lean#L55-L86) treats disjoint compact components separately.

## Constraints and measure

The connection comes from the given $g$ by the Levi-Civita construction. Its torsion vanishes and $\nabla g=0$ ([IntrinsicConnection 30–69](../Proof/JSPPenrose/IntrinsicConnection.lean#L30-L69), [IntrinsicConnection 210–229](../Proof/JSPPenrose/IntrinsicConnection.lean#L210-L229)). Unpacking the order of derivatives and tracing over a $g$-orthonormal frame $(e_i)$ gives

$$
R(X,Y)Z=\nabla_X\nabla_Y Z-\nabla_Y\nabla_X Z-\nabla_{[X,Y]}Z,\qquad
R_g=\sum_{i,j}g(e_i,R(e_i,e_j)e_j).
$$

This assigns positive scalar curvature to a round sphere ([IntrinsicCurvature 54–58](../Proof/JSPPenrose/IntrinsicCurvature.lean#L54-L58), [RiemannTensor 136–148](../Proof/JSPPenrose/RiemannTensor.lean#L136-L148), [IntrinsicScalarCurvature 104–120](../Proof/JSPPenrose/IntrinsicScalarCurvature.lean#L104-L120)). Raising one index of $k$ gives $A$ with $g(Av,w)=k(v,w)$. The contractions are $\tau=\operatorname{tr}A$ and $|k|_g^2=\operatorname{tr}(A^*A)=\sum_{i,j}k(e_i,e_j)^2$ ([IntrinsicContractions 26–57](../Proof/JSPPenrose/IntrinsicContractions.lean#L26-L57), [IntrinsicContractions 112–147](../Proof/JSPPenrose/IntrinsicContractions.lean#L112-L147)).

The tensor derivative subtracts the connection term in **each** slot. Its contraction and the derivative of the scalar trace yield

$$
2\mu=R_g+\tau^2-|k|_g^2,\qquad
J(w)=\sum_i(\nabla_{e_i}k)(e_i,w)-d\tau(w)
     =\operatorname{div}_g(k-\tau g)(w).
$$

The last equality uses metric compatibility. The squared dual norm is $\sum_i J(e_i)^2$. Lean tests the dominant energy condition (DEC) $\mu\ge |J|_g$ at every point including the boundary ([IntrinsicConnection 71–76](../Proof/JSPPenrose/IntrinsicConnection.lean#L71-L76), [IntrinsicConnection 143–159](../Proof/JSPPenrose/IntrinsicConnection.lean#L143-L159), [IntrinsicMomentum 36–81](../Proof/JSPPenrose/IntrinsicMomentum.lean#L36-L81), [IntrinsicScalarCurvature 122–135](../Proof/JSPPenrose/IntrinsicScalarCurvature.lean#L122-L135)). The end formulas agree with these intrinsic quantities, including the derivative of the full trace ([CoordinateConstraints 34–80](../Proof/JSPPenrose/CoordinateConstraints.lean#L34-L80), [CoordinateMomentum 54–94](../Proof/JSPPenrose/CoordinateMomentum.lean#L54-L94), [CoordinateScalarCurvature 90–120](../Proof/JSPPenrose/CoordinateScalarCurvature.lean#L90-L120)).

Volume is Euclidean-normalized three-dimensional Hausdorff measure for the same length distance. The chart formula gives $\sqrt{\det g}\,dx$ and the boundary has volume zero ([IntrinsicVolume 134–141](../Proof/JSPPenrose/IntrinsicVolume.lean#L134-L141), [HausdorffVolume 21–39](../Proof/JSPPenrose/HausdorffVolume.lean#L21-L39), [LocalCoordinateVolumeDensity 25–35](../Proof/JSPPenrose/LocalCoordinateVolumeDensity.lean#L25-L35), [LocalCoordinateVolumeFormula 227–241](../Proof/JSPPenrose/LocalCoordinateVolumeFormula.lean#L227-L241), [ChartVolumeComparison 118–139](../Proof/JSPPenrose/ChartVolumeComparison.lean#L118-L139)). Thus the two global integrability tests require $\int_M(|\mu|+|J|_g)\,dV_g<\infty$. Under DEC the second follows from the first ([IntegrableConstraints 29–54](../Proof/JSPPenrose/IntegrableConstraints.lean#L29-L54), [IntegrableConstraints 88–99](../Proof/JSPPenrose/IntegrableConstraints.lean#L88-L99)).

## Decay, normals and fluxes

The coordinate expressions for $g$ and $k$ apply the inverse chart differential to both input vectors. The Gram matrix is positive definite on the target, so the matrix inverse in $\tau=g^{ab}k_{ab}$ is genuine ([GlobalInitialData 154–178](../Proof/JSPPenrose/GlobalInitialData.lean#L154-L178), [GlobalInitialData 275–301](../Proof/JSPPenrose/GlobalInitialData.lean#L275-L301), [CoordinateContractions 249–262](../Proof/JSPPenrose/CoordinateContractions.lean#L249-L262)). Lean proves equivalence of its multilinear derivative norms with ordinary coordinate bounds, for one $q>1/2$ and all sufficiently large $r$ ([AsymptoticDecay 24–28](../Proof/JSPPenrose/AsymptoticDecay.lean#L24-L28), [AsymptoticDecay 71–75](../Proof/JSPPenrose/AsymptoticDecay.lean#L71-L75), [ComponentwiseDecay 196–202](../Proof/JSPPenrose/ComponentwiseDecay.lean#L196-L202), [CoordinateDecay 62–91](../Proof/JSPPenrose/CoordinateDecay.lean#L62-L91)).

$$
\partial^\alpha(g_{ij}-\delta_{ij})=O(r^{-q-|\alpha|})\quad (|\alpha|\le2),\qquad
\partial^\alpha k_{ij}=O(r^{-1-q-|\alpha|})\quad (|\alpha|\le1).
$$

The boundary normal enters $M$ toward the end. The normal of an end enclosure leaves the compact region. For an orthonormal tangent pair $(e_1,e_2)$, $H=\sum_{a=1}^2g(\nabla_{e_a}\nu,e_a)$ and the expansions are $H\pm(\tau-k(\nu,\nu))$ ([BoundaryEndDirection 140–149](../Proof/JSPPenrose/BoundaryEndDirection.lean#L140-L149), [EndEnclosure 61–73](../Proof/JSPPenrose/EndEnclosure.lean#L61-L73), [SurfaceExpansion 55–67](../Proof/JSPPenrose/SurfaceExpansion.lean#L55-L67), [SurfaceExpansion 86–97](../Proof/JSPPenrose/SurfaceExpansion.lean#L86-L97), [HorizonSign 16–25](../Proof/JSPPenrose/HorizonSign.lean#L16-L25)).

For ADM the outward normal is $n=x/r$. The measure $d\omega$ of a patch on the unit sphere is three times the Euclidean volume of its cone up to radius one. This gives ordinary solid angle with total mass $4\pi$ ([Mathlib HaarToSphere 49–71](https://github.com/leanprover-community/mathlib4/blob/e1545ebed97594477bbd88b2fe948ffce56e5af2/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L49-L71), [ADMFlux 25–49](../Proof/JSPPenrose/ADMFlux.lean#L25-L49)). With $dA_0=r^2d\omega$, the limits of the fluxes in [ADMFlux 52–65](../Proof/JSPPenrose/ADMFlux.lean#L52-L65) and [ADMFlux 83–101](../Proof/JSPPenrose/ADMFlux.lean#L83-L101) are

$$
E=\lim_{r\to\infty}\frac{1}{16\pi}\int_{S_r}(\partial_j g_{ij}-\partial_i g_{jj})n^i\,dA_0,\qquad
P_i=\lim_{r\to\infty}\frac{1}{8\pi}\int_{S_r}(k_{ij}-\tau g_{ij})n^j\,dA_0 .
$$

Here $g_{jj}$ is summed in the standard coordinate frame while $\tau$ uses $g^{-1}$ ([CoordinateConstraints 23–32](../Proof/JSPPenrose/CoordinateConstraints.lean#L23-L32), [CoordinateConstraints 52–53](../Proof/JSPPenrose/CoordinateConstraints.lean#L52-L53)). Using the $g$-normal and $g$-area in these integrals would give the same limits. In coordinates $\nu_g\,dA_g=\sqrt{\det g}\,g^{-1}n\,dA_0$. The correction is $O(r^{-q})$ times $dA_0$ and both flux coefficients are $O(r^{-1-q})$, so the integrated error is $O(r^{1-2q})\to0$ for both fluxes.

On every sufficiently large sphere the chart fields are smooth and the integrands continuous. Compactness guarantees integrability, so off-chart values and Lean’s default for nonintegrable functions cannot affect the limits ([CoordinateDecay 26–60](../Proof/JSPPenrose/CoordinateDecay.lean#L26-L60), [EnergyFluxLimit 104–118](../Proof/JSPPenrose/EnergyFluxLimit.lean#L104-L118)). Decay and $L^1$ control give integrable Euclidean divergences on a tail. The Euclidean divergence of the $i$th momentum flux field differs from $J_i$ by $O(r^{-2q-2})$. After integration over each sphere the bound is $O(r^{-2q})$, integrable for $q>1/2$ ([MomentumDecay 24–29](../Proof/JSPPenrose/MomentumDecay.lean#L24-L29), [ADMMomentumExistence 27–60](../Proof/JSPPenrose/ADMMomentumExistence.lean#L27-L60)). For energy, the auxiliary curvature flux differs from the displayed flux by a term tending to zero ([CurvatureIntegrationByParts 74–89](../Proof/JSPPenrose/CurvatureIntegrationByParts.lean#L74-L89), [EnergyFluxLimit 149–199](../Proof/JSPPenrose/EnergyFluxLimit.lean#L149-L199)). This gives limits over all real radii tending to infinity ([ADMEnergyExistence 86–123](../Proof/JSPPenrose/ADMEnergyExistence.lean#L86-L123), [ADMMomentumExistence 62–115](../Proof/JSPPenrose/ADMMomentumExistence.lean#L62-L115)).

The conclusion supplies a pair $(E,P)$ with these limits and applies to every such pair. Uniqueness follows from uniqueness of limits in the chosen chart. $P$ has Euclidean norm and $E\ge |P|$ ensures the square root defining $m=\sqrt{E^2-|P|^2}$ has nonnegative argument ([MassArea 14–25](../Proof/JSPPenrose/MassArea.lean#L14-L25), [PenroseCore 26–42](../Proof/JSPPenrose/PenroseCore.lean#L26-L42)). With nonempty boundary it proves $E>|P|$. The intermediate Riemannian comparison premise in [HorizonPenrose 44–56](../Proof/JSPPenrose/HorizonPenrose.lean#L44-L56) is discharged by [BrayHalfInequality 31–39](../Proof/JSPPenrose/BrayHalfInequality.lean#L31-L39) at [HorizonVerified 19–28](../Proof/JSPPenrose/HorizonVerified.lean#L19-L28). The result holds for every admissible end chart. It does not separately assert a transformation law between charts.
