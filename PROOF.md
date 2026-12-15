# Guide to the formal proof

Begin with the [statement](STATEMENT.md). The main declaration [spacetime_penrose](Proof/Penrose.lean#L25-L42) separates the geometry of the end from the proof on a nonempty core. [PenroseCore](Proof/JSPPenrose/PenroseCore.lean) then splits according to whether the boundary is empty. The nonempty case carries the sharp area estimate. The empty case requires a separate argument ruling out nonzero null ADM four-momentum.

The [paper](manuscript/README.md) gives the mathematical motivation and organization. This guide follows the dependencies of the formal proof. Several constructions differ, particularly the Riemannian comparison, the implementation of equality rigidity and the treatment of zero mass.

## 1. Charges and area

[Energy](Proof/JSPPenrose/ADMEnergyExistence.lean) and [momentum](Proof/JSPPenrose/ADMMomentumExistence.lean) flux convergence follow from the coordinate constraints and decay. The divergence errors on spheres are integrable at infinity at the stated exponent. The proof uses all sufficiently large real radii. See the [flux calculations](docs/InitialData.md).

For a surface touching the boundary, [push it slightly into the interior](Proof/JSPPenrose/BoundaryAreaApproximation.lean) and pass to the infimum. [Restricting to the frontier toward the end](Proof/JSPPenrose/InteriorSurfaceCorrespondence.lean) preserves the infimum. With a nonempty boundary the [area infimum is positive](Proof/JSPPenrose/MinimumEnclosingAreaPositive.lean). The [area audit](docs/Area.md) explains which surface classes enter these reductions.

## 2. Mixed signs and comparison on a double

The [numerical reduction](Proof/JSPPenrose/AMOuterNumerical.lean) takes as input a Riemannian comparison for a half of a reflected double. Section 4 below explains where Lean proves this comparison.

* [Rest-end replacement](Proof/JSPPenrose/RestReplacement.lean) transfers inequalities from data with zero momentum at the modified end. The proof controls the area from the side needed for the inequality. It does not require minimizing surfaces to converge under the replacement.
* The two signs enter separate searches. A [common level](Proof/JSPPenrose/GenericSearchLevel.lean) can avoid jumps for the searches even though the second search region depends on the first. [Regularity](Proof/JSPPenrose/AMOuterRegularity.lean) at a free level follows from local graph estimates, including a [height strip bound](Proof/JSPPenrose/AMOuterHeightStrip.lean), and exclusion of touching sheets. [GenericPair](Proof/JSPPenrose/GenericPair.lean) combines the searches with separated neighborhoods.
* [GenericReduction](Proof/JSPPenrose/GenericReduction.lean) constructs preparations for the reflected problem. The [collar comparison](Proof/JSPPenrose/PreparedCollarComparison.lean) controls the enclosing area by horizontal compression. The preparations used for different tolerances can have different seams and underlying doubles. [PreparedRestLimit](Proof/JSPPenrose/PreparedRestLimit.lean) takes the numerical limit without identifying those manifolds.

## 3. The derivative estimate and the strict height estimate

These are two different uniformity assertions. Their combined statement is [two_end_full_path_pair](Proof/FullPathPair.lean#L35-L54). On the truncation $D$ with outer radii $R,T$, write $F,Z$ for the two fields, $n$ for the profile parameter, $\tau>0$ for capillarity and $s\in[0,4]$ for the homotopy parameter. The implicit height $H$ satisfies

$$
H+\tfrac18\log(1+\lambda_n(H)^2\lVert\nabla F\rVert_g^2)=Z .
$$

For fixed prepared geometry, profile, $\varepsilon>0$ and admissible penalty, the order of choice is

$$
\exists\ell\in(-\varepsilon,0)\quad
\forall\tau>0\quad\exists r>0\quad\forall R,T\ge r\quad
\forall\delta\in(0,1/8]\quad\exists G\ge0\quad\forall s,F,Z .
$$

For each regular solution along the path with $H\ge-\varepsilon$ on $D$, the theorem gives $H\ge\ell$ everywhere, and each of $|F|,|Z|,\lVert\nabla_D F\rVert,\lVert\nabla_D Z\rVert$ is at most $G$. The within-derivatives include the two outer faces. **The lower height bound is chosen before the radii. The bound for both derivatives may depend on the cut.**

1. [TwoEndGradient](Proof/TwoEndGradient.lean#L83-L131) combines a [local interior estimate](Proof/C1ManifoldInteriorGradient.lean) with estimates on the [two actual spheres](Proof/JSPPenrose/C1TensorActualSphereGradient.lean). The [boundary estimate](Proof/JSPPenrose/PhysicalC1DirichletGradient.lean) treats the second field at its available regularity. Compactness yields a common bound on the cut. The [ceiling over the tensor support](Proof/ActiveSupportCeiling.lean) and [scalar maximum argument](Proof/TwoEndScalarMaximum.lean) supply the value control used by [FullPathGradient](Proof/FullPathGradient.lean).
2. [BothOuterHeights](Proof/JSPPenrose/BothOuterHeights.lean) gives the boundary separation. The [height band lemma](Proof/ProfileEstimates/UniformHeightBand.lean#L37-L65) improves the closed lower bound using the two equations and the penalty. [TwoEndUniformHeight](Proof/TwoEndUniformHeight.lean) supplies the uniform version. [TwoEndClosedHeight](Proof/TwoEndClosedHeight.lean) treats the actual penalty size on the closed homotopy.
3. The closed constraint is a test on possible fixed points in the continuation argument. [PreparedHolderPath](Proof/JSPPenrose/PreparedHolderPath.lean#L29-L70) shows that these fixed points lie strictly inside it. [PreparedCoupledExistence](Proof/JSPPenrose/PreparedCoupledExistence.lean) produces a solution satisfying the strict constraint. [PreparedSymmetricExistence](Proof/JSPPenrose/PreparedSymmetricExistence.lean) gives the odd and even fields on symmetric cuts. Thus no bound or solution of the auxiliary system is required of the initial data in [Penrose](Proof/Penrose.lean).
4. In the exhaustion one uses separate bounds. If $Z\le B$, positivity and monotonicity of $\lambda_n$ give $\lVert\nabla_D F\rVert\le e^{4(B+\varepsilon)}/\lambda_n(-\varepsilon)$. [ExhaustionFirstBounds](Proof/JSPPenrose/ExhaustionFirstBounds.lean#L27-L75) makes the first-field estimate uniform over large cuts at fixed parameters. [ExhaustionHeightLimit](Proof/JSPPenrose/ExhaustionHeightLimit.lean) passes local first jets and the same $\ell$ to the limit. [PreparedClassicalDouble](Proof/JSPPenrose/PreparedClassicalDouble.lean#L35-L59) obtains the two equations, regularity, parity and strict margin on the double.

## 4. Closing the Riemannian comparison

[PreparedDeformation](Proof/JSPPenrose/PreparedDeformation.lean) uses the equations to control the physical metric, the error in scalar curvature and the ends. [PreparedCurvatureIntegral](Proof/JSPPenrose/PreparedCurvatureIntegral.lean) and [PreparedMinimalHalf](Proof/JSPPenrose/PreparedMinimalHalf.lean) give a complete time-symmetric comparison with integrable curvature and minimal seam. If $a(A)=\sqrt{A/(16\pi)}$, the [reduction](Proof/JSPPenrose/PreparedRiemannianReduction.lean#L37-L54) gives

$$
a(A_{\min})\le C e^{2\varepsilon} a(A_{\rm half}),\qquad
E_{\rm half}\le m_{\rm rest}+\eta .
$$

The area comparison comes from [HalfMetricArea](Proof/JSPPenrose/HalfMetricArea.lean). The mass comparison still requires $a(A_{\rm half})\le E_{\rm half}$. To see that this premise has been discharged, follow these declarations.

* [HalfInequality](Proof/JSPPenrose/PreparedRestLimit.lean#L31-L37) names the precise intermediate proposition. [BrayHalfStep](Proof/JSPPenrose/BrayHalfStep.lean) controls one conformal step and its area error. [BrayHalfMinFlow](Proof/JSPPenrose/BrayHalfMinFlow.lean) passes from finite sequences to terminal tests.
* [BrayHalfSpectralReduction](Proof/JSPPenrose/BrayHalfSpectralReduction.lean) reduces the needed capacity comparison to a bound for the scalar energy of exterior test functions. The proof of [spectral](Proof/JSPPenrose/BrayHalfInequality.lean#L20-L30) assumes a strict gap, constructs a strict cut and [smooths the seam](Proof/JSPPenrose/BrayHalfRollSeam.lean) at controlled cost. The obstruction argument uses the [spectral obstruction on a reflected manifold](Proof/JSPPenrose/BrayHalfSpectralObstruction.lean).
* [BrayHalf.half_inequality](Proof/JSPPenrose/BrayHalfInequality.lean#L31-L39) proves the universally quantified proposition. [HorizonVerified](Proof/JSPPenrose/HorizonVerified.lean) applies it. Sending the analytic errors to zero and $C$ down to one gives the sharp constant. [HorizonPenrose](Proof/JSPPenrose/HorizonPenrose.lean) also uses positivity of the enclosing area to get strict timelikeness.

## 5. Positive-mass equality on the entire original manifold

There are two issues here. A minimizing frontier need not initially coincide with the boundary. Even a static metric identified as Schwarzschild would still require reconstruction of the original slice and $k$.

1. [CutSelected](Proof/JSPPenrose/CutSelected.lean) uses the area variation to select a volume-maximal limit. The free part has zero mean curvature and zero tangential tensor trace. [CutSelectedExterior](Proof/JSPPenrose/CutSelectedExterior.lean) constructs the associated connected exterior. [CutSectionRigidity](Proof/JSPPenrose/CutSectionRigidity.lean) transfers the charges, marginality and equality to this exterior and applies the argument for a cut at the boundary.
2. [HorizonSection](Proof/JSPPenrose/HorizonSection.lean) and [HorizonWall](Proof/JSPPenrose/HorizonWall.lean) give connectedness. [AMOuterDoubleRigidity](Proof/JSPPenrose/AMOuterDoubleRigidity.lean) shows why no part of the original data can be lost. A selected section wholly in the interior would be a connected enclosure with both expansions zero. Its exclusion forces the selected exterior to be the whole manifold. Either outermost test suffices.
3. The variational proof uses variations of [both ADM charges](Proof/JSPPenrose/MixedCharge.lean) and [normalization of the supporting functional](Proof/JSPPenrose/NormalizeRigidity.lean). [StationaryRealization](Proof/JSPPenrose/StationaryRealization.lean) uses the resulting adjoint, lapse positivity and the boundary variations. Follow [StationarySchwarzschild](Proof/JSPPenrose/StationarySchwarzschild.lean), the [twist argument](Proof/JSPPenrose/TwistPhysicalRigidity.lean) and the [Robinson identity](Proof/JSPPenrose/StaticRobinson.lean) for the passage to the static geometry and its radial equation.
4. [KruskalOriginalRigidity](Proof/JSPPenrose/KruskalOriginalRigidity.lean) returns to the original manifold. [KruskalTensors](Proof/JSPPenrose/KruskalTensors.lean) transfers the tensors at the boundary, including transverse directions. The [rigidity audit](docs/Rigidity.md) derives the Schwarzschild metric in these coordinates and explains the second fundamental form convention.
5. [HorizonRoundConnected](Proof/JSPPenrose/HorizonRoundConnected.lean) identifies the area and connectedness of the original horizon. [AMRoundMetric](Proof/JSPPenrose/AMRoundMetric.lean) and [AMRoundLocal](Proof/JSPPenrose/AMRoundLocal.lean) identify the angular pullback and its local inverse. The two stereographic lifts in [BrayRoundGlobal](Proof/JSPPenrose/BrayRoundGlobal.lean) give a global diffeomorphism. [Horizon](Proof/Horizon.lean) combines these results.

## 6. Empty boundary and zero mass

[NullBallTimelike](Proof/JSPPenrose/NullBallTimelike.lean) uses a conformal excision and the trapped-boundary result under strict dominant energy. [NullEnergy](Proof/JSPPenrose/NullEnergy.lean) and [NullPositive](Proof/JSPPenrose/NullPositive.lean) pass to the causal bound for the original data.

Suppose $\lVert w\rVert=1$ and $E+\langle w,P\rangle=0$. [NullStationarity](Proof/JSPPenrose/NullStationarity.lean) produces a lapse and shift approaching $(1,w)$. [Null rigidity](Proof/JSPPenrose/AMOuterNullRigidity.lean) and the [electric identity](Proof/JSPPenrose/BrayNullElectric.lean) yield the parallel equations $\nabla u=-k^\sharp Y$ and $\nabla_vY=-u k^\sharp v$. [Transverse Codazzi](Proof/JSPPenrose/BrayNullCodazzi.lean) improves [decay of the curl](Proof/JSPPenrose/AMOuterTransverseDecay.lean). To integrate with unequal decay rates, [NullSlabStretch](Proof/JSPPenrose/NullSlabStretch.lean) uses length scale $t$ along $w$ and $t^4$ transversely. The [resulting momentum identity](Proof/JSPPenrose/NullSlabMomentum.lean) gives $\langle w,P\rangle=0$.

[NullParallelSupport](Proof/JSPPenrose/NullParallelSupport.lean) consequently gives $E=0$ in a supporting direction. [NullRest](Proof/JSPPenrose/NullRest.lean) rules out nonzero null momentum by taking $w=-P/\lVert P\rVert$ when $P\ne0$. Once all charges vanish, every unit direction supports the data. The parallel fields supply a closed coframe. [BrayNullDevelop](Proof/JSPPenrose/BrayNullDevelop.lean) constructs a global spatial diffeomorphism without assuming simple connectivity, and [AMOuterCoframePrimitive](Proof/JSPPenrose/AMOuterCoframePrimitive.lean) supplies the time coordinate. [NullMinkowski](Proof/JSPPenrose/NullMinkowski.lean) verifies both induced forms on the entire graph.

## 7. Concrete examples

[Sharpness](Proof/Sharpness.lean) uses the [isotropic model](Proof/JSPPenrose/SchwarzExampleBase.lean) and [two choices of ambient manifold](Proof/JSPPenrose/AMExampleScope.lean). The [charge calculation](Proof/JSPPenrose/SchwarzExampleCharges.lean) gives $(2,0)$. The [outermost test](Proof/JSPPenrose/SchwarzExampleOuter.lean) uses a point of maximum radius. [Radial projection](Proof/JSPPenrose/BrayExampleArea.lean) gives the lower area bound, and [coordinate spheres](Proof/JSPPenrose/BrayExampleUpper.lean) of area $4\pi r^2(1+1/r)^4$ give the matching upper bound as $r\downarrow1$. This calculates the area independently of the mass inequality. The connected example applies the rigidity theorem for its realization. The disconnected example uses a [rank obstruction](Proof/JSPPenrose/BrayExampleNullRank.lean) that only needs spacelikeness.
