# What the equality realization gives

The two predicates describe proper smooth spacelike embeddings of the original three-manifold, including its boundary, with the prescribed metric and second fundamental form.

The equality conclusion in [Penrose 29–72](../Proof/Penrose.lean#L29-L72) uses $m=\sqrt{E^2-\lVert P\rVert^2}$ from [ADMFlux 83–101](../Proof/JSPPenrose/ADMFlux.lean#L83-L101) and [MassArea 14–20](../Proof/JSPPenrose/MassArea.lean#L14-L20). Causality in each conclusion makes the radicand nonnegative. [PenroseCore 20–42](../Proof/JSPPenrose/PenroseCore.lean#L20-L42) separates the zero-mass and positive-mass cases. The proof with a nonempty boundary returns the positive branch directly, including under the uniform-sign test ([PenroseOneEnd 20–47](../Proof/JSPPenrose/PenroseOneEnd.lean#L20-L47)). The original data have a positive definite metric and a smooth symmetric $k$ on the **full** three-dimensional tangent space at every point ([CoordinateConstraints 23–24](../Proof/JSPPenrose/CoordinateConstraints.lean#L23-L24), [GlobalInitialData 33–49](../Proof/JSPPenrose/GlobalInitialData.lean#L33-L49)).

## The positive-mass target

`Patch.Realizes` requires $m>0$, a proper closed topological embedding $A$, global $C^\infty$ regularity and an injective differential everywhere. Its five real coordinates are $(U,V,\omega)$ with $\omega\in\mathbb R^3$. The interior satisfies $U<0<V$ and the boundary satisfies $U\le0\le V$, $UV=0$. Both require $\lVert\omega\rVert=1$ ([KruskalOriginalRigidity 66–76](../Proof/JSPPenrose/KruskalOriginalRigidity.lean#L66-L76), [KruskalMetric 17–28](../Proof/JSPPenrose/KruskalMetric.lean#L17-L28), [HorizonKruskal 78–81](../Proof/JSPPenrose/HorizonKruskal.lean#L78-L81), [KruskalHorizonData 43–51](../Proof/JSPPenrose/KruskalHorizonData.lean#L43-L51)). Thus $A$ takes values in the smooth four-manifold $\{UV<1\}\times S^2$. The embedding, immersion and properness descend to this target by restriction. Lean encodes the spacetime through these equations and metric coefficients in ambient coordinates.

Put $s=1-2m/r$, $h(s)=e^{1/(2(1-s))}/\sqrt{1-s}$. Then

$$
-UV=s h(s)^2=(r/(2m)-1)e^{r/(2m)},\qquad
\frac{d}{ds}(s h^2)=\frac{e^{1/(1-s)}}{(1-s)^3}>0 .
$$

This fixes $r>0$ smoothly, including at $s=0$ where $r=2m$. As $s$ runs from $-\infty$ to $1$, $-UV$ ranges over $(-1,\infty)$. The bilinear coefficient of $v_Uw_V+v_Vw_U$ is $-8m^2/h^2$. Hence its quadratic form is

$$
\bar g=-\frac{32m^3}{r}e^{-r/(2m)}\,dU\,dV+r^2 d\omega^2 .
$$

It has Lorentzian signature even at $U=V=0$. See [SchwarzschildSignedHorizon 10–31](../Proof/JSPPenrose/SchwarzschildSignedHorizon.lean#L10-L31), [KruskalMetric 35–49](../Proof/JSPPenrose/KruskalMetric.lean#L35-L49), [KruskalNormRate 23–40](../Proof/JSPPenrose/KruskalNormRate.lean#L23-L40) and [KruskalBilinear 20–27](../Proof/JSPPenrose/KruskalBilinear.lean#L20-L27).

## The exterior and the image

[KruskalExteriorData 42–81](../Proof/JSPPenrose/KruskalExteriorData.lean#L42-L81) requires that $A$ agree **on a neighborhood** with the Kruskal transform of $(y,T)=(c(x),H(c(x)))$. The derivative of $c$ is invertible ([KruskalOriginalChart 53–61](../Proof/JSPPenrose/KruskalOriginalChart.lean#L53-L61)). For $\rho=|y|>m/2$, $\phi=1+m/(2\rho)$, one has $r=\rho\phi^2$, $s=((1-m/(2\rho))/\phi)^2$. Substituting

$$
(U,V)=\sqrt{r/(2m)-1}\,(-e^{(r-T)/(4m)}, e^{(r+T)/(4m)})
$$

gives $-s\,dT^2+s^{-1}dr^2+r^2d\omega^2=-s\,dT^2+\phi^4|dy|^2$. The two coordinate metrics therefore agree ([SchwarzschildTimeGraph 17–45](../Proof/JSPPenrose/SchwarzschildTimeGraph.lean#L17-L45), [KruskalVelocity 31–47](../Proof/JSPPenrose/KruskalVelocity.lean#L31-L47), [SchwarzschildPolar 57–93](../Proof/JSPPenrose/SchwarzschildPolar.lean#L57-L93)).

With $C=\phi^4-s|\nabla H|^2>0$ the graph is spacelike, and its future unit normal in space-first order is $n=((s/\phi^4)\nabla H,1)/\sqrt{sC/\phi^4}$ ([SchwarzschildTimeGraph 60–129](../Proof/JSPPenrose/SchwarzschildTimeGraph.lean#L60-L129)). Increasing $T$ has null components $(-U,V)/(4m)$, both positive. The spacetime Christoffel coefficients used in the graph acceleration satisfy the Koszul identity ([SchwarzschildGraphCurvature 20–56](../Proof/JSPPenrose/SchwarzschildGraphCurvature.lean#L20-L56)). The two equalities in `AtExterior` give the metric pullback and

$$
k(v,w)=-\bar g(n,\bar\nabla_v dA(w))=\bar g(\bar\nabla_v n,dA(w)).
$$

The second derivative of a change of source coordinates contributes a tangent vector, annihilated by $n$. This sign agrees with the expansions $H_\Sigma\pm\operatorname{tr}_\Sigma k$ for outward null directions $\nu\pm n$ with spatial outward normal $\nu$ ([HorizonSign 11–25](../Proof/JSPPenrose/HorizonSign.lean#L11-L25), [SurfaceExpansion 55–67](../Proof/JSPPenrose/SurfaceExpansion.lean#L55-L67), [SurfaceExpansion 86–96](../Proof/JSPPenrose/SurfaceExpansion.lean#L86-L96)).

The construction gives one graph over the entire isotropic exterior. The chart covers all of $\rho>m/2$. Its source identifies with the entire original interior and the transfer preserves both tensors ([StaticIdentification 24–48](../Proof/JSPPenrose/StaticIdentification.lean#L24-L48), [SchwarzschildInteriorGraph 32–41](../Proof/JSPPenrose/SchwarzschildInteriorGraph.lean#L32-L41), [HorizonCalibrated 54–71](../Proof/JSPPenrose/HorizonCalibrated.lean#L54-L71), [KruskalInteriorChart 65–87](../Proof/JSPPenrose/KruskalInteriorChart.lean#L65-L87), [KruskalOriginalRigidity 78–114](../Proof/JSPPenrose/KruskalOriginalRigidity.lean#L78-L114)). The graph extends by density. Equal horizon angles determine the same limiting radial ray and hence the same source point. Properness follows since $s\to1$ at infinity forces $-UV\to\infty$ ([HorizonExtension 74–108](../Proof/JSPPenrose/HorizonExtension.lean#L74-L108), [HorizonSeparation 57–83](../Proof/JSPPenrose/HorizonSeparation.lean#L57-L83), [HorizonClosedGraph 43–86](../Proof/JSPPenrose/HorizonClosedGraph.lean#L43-L86), [KruskalProper 48–65](../Proof/JSPPenrose/KruskalProper.lean#L48-L65)).

The boundary angle map is onto $S^2$ when the boundary is nonempty. A tangent vector along a regular horizon with zero angular velocity is null or zero. At the bifurcation sphere both null coordinates have extrema on the boundary, so their boundary differentials vanish. Spacelikeness and immersion therefore give an injective angular differential. The angular image is open by local invertibility and closed by compactness. [Horizon.lean](../Proof/Horizon.lean#L38-L83) proves that in the positive-mass equality case the boundary is connected, angular projection is a diffeomorphism, and the boundary metric is the round metric of radius $2m$. The predicate itself makes no assertion that the hypersurface is Cauchy for the entire spacetime.

## The horizon and the second derivative

At a regular horizon the static time is $\mp2m\log s+B$ with smooth remainder $B$. Substitution leaves a factor $s$ on one null coordinate and a smooth nonzero factor on the other. At a bifurcation point the proof constructs a smooth signed square root of $s$ from a boundary defining function. Both null coordinates vanish there. The angular map extends smoothly in both cases ([SchwarzschildSignedHorizon 33–42](../Proof/JSPPenrose/SchwarzschildSignedHorizon.lean#L33-L42), [SchwarzschildSignedHorizon 88–103](../Proof/JSPPenrose/SchwarzschildSignedHorizon.lean#L88-L103), [HorizonBranches 90–93](../Proof/JSPPenrose/HorizonBranches.lean#L90-L93), [HorizonRegularExtension 33–75](../Proof/JSPPenrose/HorizonRegularExtension.lean#L33-L75), [HorizonBifurcate 35–82](../Proof/JSPPenrose/HorizonBifurcate.lean#L35-L82), [HorizonBifurcateExtension 32–60](../Proof/JSPPenrose/HorizonBifurcateExtension.lean#L32-L60), [HorizonKruskal 40–106](../Proof/JSPPenrose/HorizonKruskal.lean#L40-L106)).

`AtSeam` gives $A=g\circ c$ on a neighborhood in the original manifold, with a smooth local representative, invertible $dc$, and a unit timelike normal with both null components positive. The normal and all image velocities have angular components tangent to the sphere. A spacelike tangent three-plane determines its future unit normal smoothly, so local choices agree. Smooth division also treats the vanishing lapse at bifurcation ([KruskalPlacement 60–74](../Proof/JSPPenrose/KruskalPlacement.lean#L60-L74), [KruskalNormalSmooth 71–93](../Proof/JSPPenrose/KruskalNormalSmooth.lean#L71-L93), [KruskalSeamNormal 41–47](../Proof/JSPPenrose/KruskalSeamNormal.lean#L41-L47), [KruskalSeamNormal 63–89](../Proof/JSPPenrose/KruskalSeamNormal.lean#L63-L89)).

Write $B_s=\bar g$, $\dot B_s=\partial_s B_s$, $p=g(z)$, $v=Dg_z\xi$ and $b=D^2g_z(\xi,\xi)$. The code defines `bending` by

$$
Q(\xi)=2B_s(b,n)+2\,ds_p(v)\dot B_s(v,n)-ds_p(n)\dot B_s(v,v).
$$

Here $ds_p(v)=-(Vv_U+Uv_V)(1-s)^3 e^{-1/(1-s)}$ stays regular at $s=0$. By the Koszul formula, $Q(\xi)$ is twice the normal pairing of covariant acceleration. The Euclidean radial component of angular acceleration pairs to zero with $n$. Polarizing gives $k(\xi,\zeta)=(Q(\xi)+Q(\zeta)-Q(\xi+\zeta))/4$ in these local coordinates, with the same sign and normalization as in the exterior ([KruskalAcceleration 23–27](../Proof/JSPPenrose/KruskalAcceleration.lean#L23-L27), [KruskalTwoJet 24–41](../Proof/JSPPenrose/KruskalTwoJet.lean#L24-L41), [KruskalLie 48–56](../Proof/JSPPenrose/KruskalLie.lean#L48-L56), [KruskalSecondForm 38–40](../Proof/JSPPenrose/KruskalSecondForm.lean#L38-L40)).

At the horizon the proof transfers both tensors using the inverse differential of $c$ and one-sided continuity. In particular it tests all pairs of original tangent vectors, including transverse directions. The identity $Q(\xi)=-2k(\xi,\xi)$ holds on the open side and passes to the horizon by continuity ([KruskalTensors 58–89](../Proof/JSPPenrose/KruskalTensors.lean#L58-L89), [KruskalSecondForm 58–90](../Proof/JSPPenrose/KruskalSecondForm.lean#L58-L90), [KruskalHorizonData 43–92](../Proof/JSPPenrose/KruskalHorizonData.lean#L43-L92)). Values of an extension on the unused side cannot alter these derivatives, which are fixed by the interior jets.

## Zero mass

An empty boundary gives zero area radius ([TimelikeLimit 57–64](../Proof/JSPPenrose/TimelikeLimit.lean#L57-L64)). At equality the proof obtains a global spatial diffeomorphism $p$ onto $\mathbb R^3$ and a time primitive $t$ ([NullRest 34–63](../Proof/JSPPenrose/NullRest.lean#L34-L63), [BrayNullDevelop 22–32](../Proof/JSPPenrose/BrayNullDevelop.lean#L22-L32), [AMOuterCoframePrimitive 44–67](../Proof/JSPPenrose/AMOuterCoframePrimitive.lean#L44-L67)). In time-first order $A=(t,p)$ is an entire graph. Its continuous left inverse gives a closed embedding. For $\eta=-dt^2+|dp|^2$, the code proves $A^*\eta=\gamma$ for the prescribed metric $\gamma$ and $k(v,w)=\eta(dn(v),dA(w))$ with a smooth future unit normal ([NullMinkowski 28–42](../Proof/JSPPenrose/NullMinkowski.lean#L28-L42), [NullMinkowski 63–90](../Proof/JSPPenrose/NullMinkowski.lean#L63-L90), [AMOuterCoframeMetric 55–81](../Proof/JSPPenrose/AMOuterCoframeMetric.lean#L55-L81), [AMOuterCoframeFinal 47–53](../Proof/JSPPenrose/AMOuterCoframeFinal.lean#L47-L53)). The zero-mass convention is the regular Minkowski extension of Schwarzschild, including the spatial origin.
