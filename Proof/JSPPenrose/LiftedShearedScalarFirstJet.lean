module

public import JSPPenrose.BoundarySemilinearBootstrap
public import JSPPenrose.LiftedShearedSourceIdentity

/-!
The actual lifted scalar equation gives the low-order inputs to the
boundary bootstrap. The source is evaluated at the homogeneous-Neumann
unknown plus its scaled fixed lift. All constants precede the unknown,
scale and C0 bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NeumannReflection RegularizedNorm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

set_option maxHeartbeats 1600000 in
theorem exists_uniform_lifted_sheared_scalar_firstJet
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0 (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hshear : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff)
    (hcutoffSource : tsupport cutoff ∩ range (𝓡∂ 3) ⊆ change.source)
    (hnonempty : (tsupport cutoff ∩ range (𝓡∂ 3)).Nonempty)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (base : SpatialPoint) (hbase : base 0 = 0)
    {radius h3Radius middleRadius sourceRadius outerRadius : ℝ}
    (hradius : 0 < radius) (hfirst : radius < h3Radius) (hsecond : h3Radius < middleRadius)
    (hthird : middleRadius < sourceRadius) (hfourth : sourceRadius < outerRadius)
    (hone : ∀ point ∈ closedBall base outerRadius, 0 ≤ point 0 → cutoff point = 1)
    (extension : TensorField) (operator : FullEllipticOp 3)
    (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hprincipal : operator.a = reflectedMatrix 0 extension)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hextension : ∀ point ∈ ball base outerRadius, 0 ≤ point 0 → ∀ row column,
      extension point row column = weightedInverseMetric
        (BoundaryShear.pulledBackMetric 0
          (BoundaryShear.boundaryCoefficient 0
            (fun other => (metricInBoundaryCoordinates center data other)⁻¹))
          (metricInBoundaryCoordinates center data)) point column row)
    (hextensionRegular : ∀ row column,
      ∀ point ∈ closedBall base middleRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        ContDiffWithinAt ℝ 2 (fun other => extension other row column)
          (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hmixed : ∀ row column, ¬(row = 0 ↔ column = 0) →
      ∀ point ∈ ball base sourceRadius, point 0 = 0 → extension point row column = 0)
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hboundNonnegative : 0 ≤ coefficientBound) :
    let shear := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let parametrization := shearParametrization center shear
    let metric := BoundaryShear.pulledBackMetric 0 shear (metricInBoundaryCoordinates center data)
    let inverse := fun point => (metric point)⁻¹
    let weight := fun point => Real.sqrt (metric point).det * drift (parametrization point)
    let coordinateRegularizer := regularizer ∘ parametrization
    let coordinateForcing := fun point => Real.sqrt (metric point).det *
      (forcing (parametrization point) + data.laplacian lift (parametrization point))
    let sourceDomain := closedBall base sourceRadius ∩ {point : SpatialPoint | 0 ≤ point 0}
    let sourceUpper := ball base sourceRadius ∩ upperHalfSpace (0 : SpatialIndex)
    ContDiffOn ℝ 1 inverse sourceDomain →
    ContDiffOn ℝ 1 weight sourceDomain →
    ContDiffOn ℝ 1 coordinateRegularizer sourceDomain →
    ContDiffOn ℝ 1 coordinateForcing sourceDomain →
    (∀ point ∈ sourceDomain, coordinateRegularizer point ≠ 0) →
    (∀ point ∈ sourceDomain, ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM (inverse point) vector, vector⟫) →
    (∀ point ∈ sourceUpper, ‖Elliptic.matrixCLM (inverse point)‖ ≤ coefficientBound) →
    (∀ point ∈ sourceUpper, ‖fderiv ℝ inverse point‖ ≤ coefficientBound) →
    (∀ point ∈ sourceUpper, |weight point| ≤ coefficientBound) →
    (∀ point ∈ sourceUpper, ‖fderiv ℝ weight point‖ ≤ coefficientBound) →
    (∀ point ∈ sourceUpper, |coordinateRegularizer point| ≤ coefficientBound) →
    (∀ point ∈ sourceUpper, ‖fderiv ℝ coordinateRegularizer point‖ ≤ coefficientBound) →
    (∀ point ∈ sourceUpper, |coordinateForcing point| ≤ coefficientBound) →
    (∀ point ∈ sourceUpper, ‖fderiv ℝ coordinateForcing point‖ ≤ coefficientBound) →
    ∃ constant ≥ (0 : ℝ), ∀ (function : M → ℝ) (scale bound : ℝ),
      0 ≤ bound → |scale| ≤ 1 → scale ≠ 0 →
      (∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (parametrization point)) →
      (∀ point ∈ tsupport cutoff, 0 < point 0 →
        -data.laplacian function (parametrization point) =
          data.regularizedLaplacianSource (fun other => function other + scale * lift other)
            drift (fun other => scale * regularizer other) (fun other => scale * forcing other)
            (parametrization point) + scale * data.laplacian lift (parametrization point)) →
      (∀ point : BoundaryPoint M, point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
        (extChartAt (𝓡∂ 3) center.val) point.val ∈ tsupport cutoff →
          mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) →
      (∀ point ∈ tsupport cutoff, 0 ≤ point 0 → |function (parametrization point)| ≤ bound) →
      (∀ point ∈ closedBall base radius ∩ range (𝓡∂ 3),
        ‖scalarFirstJetWithin (closedBall base radius ∩ range (𝓡∂ 3))
          (function ∘ parametrization) point‖ ≤ constant * (1 + bound)) ∧
      ∀ first ∈ closedBall base radius ∩ range (𝓡∂ 3),
        ∀ last ∈ closedBall base radius ∩ range (𝓡∂ 3),
          dist (fderivWithin ℝ (function ∘ parametrization)
              (closedBall base radius ∩ range (𝓡∂ 3)) first)
            (fderivWithin ℝ (function ∘ parametrization)
              (closedBall base radius ∩ range (𝓡∂ 3)) last) ≤
            constant * (1 + bound) * dist first last ^ (1 / 2 : ℝ) := by
  dsimp only
  let shear := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let parametrization := shearParametrization center shear
  let metric := BoundaryShear.pulledBackMetric 0 shear (metricInBoundaryCoordinates center data)
  let inverse := fun point => (metric point)⁻¹
  let weight := fun point => Real.sqrt (metric point).det * drift (parametrization point)
  let coordinateRegularizer := regularizer ∘ parametrization
  let coordinateForcing := fun point => Real.sqrt (metric point).det *
    (forcing (parametrization point) + data.laplacian lift (parametrization point))
  let sourceDomain := closedBall base sourceRadius ∩ {point : SpatialPoint | 0 ≤ point 0}
  let sourceUpper := ball base sourceRadius ∩ upperHalfSpace (0 : SpatialIndex)
  let outerDomain := closedBall base outerRadius ∩ {point : SpatialPoint | 0 ≤ point 0}
  let outerUpper := ball base outerRadius ∩ upperHalfSpace (0 : SpatialIndex)
  intro hinverseMetric hweight hcoordinateRegularizer hcoordinateForcing hregularizerNonzero
    hcoercive hinverseBound hinverseDerivativeBound hweightBound hweightDerivativeBound
    hregularizerBound hregularizerDerivativeBound hforcingBound hforcingDerivativeBound
  have hsourceRadius : 0 < sourceRadius := ((hradius.trans hfirst).trans hsecond).trans hthird
  have houterRadius : 0 < outerRadius := hsourceRadius.trans hfourth
  have hsourceOuter : sourceDomain ⊆ outerDomain := by
    intro point hpoint
    exact ⟨closedBall_subset_closedBall hfourth.le hpoint.1, hpoint.2⟩
  have houterSupport (point : SpatialPoint) (hpoint : point ∈ closedBall base outerRadius)
      (hnonnegative : 0 ≤ point 0) : point ∈ tsupport cutoff := by
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [hone point hpoint hnonnegative]
    exact one_ne_zero
  have hclosedRegion (point : SpatialPoint) (hpoint : point ∈ closedBall base outerRadius)
      (hnonnegative : 0 ≤ point 0) : point ∈ change.source := by
    apply hcutoffSource
    refine ⟨houterSupport point hpoint hnonnegative, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hnonnegative
  have hregion (point : SpatialPoint) (hpoint : point ∈ ball base outerRadius)
      (hnonnegative : 0 ≤ point 0) : point ∈ change.source :=
    hclosedRegion point (ball_subset_closedBall hpoint) hnonnegative
  have hshearRegular (point : SpatialPoint) (hpoint : point ∈ closedBall base outerRadius)
      (hnonnegative : 0 ≤ point 0) : ContDiffAt ℝ ∞ shear point :=
    (hshear point (hclosedRegion point hpoint hnonnegative)).contDiffAt
      (change.open_source.mem_nhds (hclosedRegion point hpoint hnonnegative))
  have htarget (point : SpatialPoint) (hpoint : point ∈ closedBall base outerRadius)
      (hnonnegative : 0 ≤ point 0) :
      BoundaryShear.shearMap 0 shear point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    apply hmaps
    refine ⟨hclosedRegion point hpoint hnonnegative, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hnonnegative
  have houterRange : outerDomain ⊆ range (𝓡∂ 3) := by
    intro point hpoint
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hliftCoordinate : ContDiffOn ℝ 2 (lift ∘ parametrization) sourceDomain := by
    intro point hpoint
    have hpointOuter := hsourceOuter hpoint
    have hnonnegative : 0 ≤ point 0 := hpointOuter.2
    have hregular := shearScalar_contDiffWithinAt_two center shear
      (BoundaryShear.boundaryCoefficient_normal 0 _) lift
      (hshearRegular point hpointOuter.1 hnonnegative) (htarget point hpointOuter.1 hnonnegative)
      ((hlift.contMDiffAt (x := parametrization point)).of_le (by norm_num))
    exact hregular.mono (hsourceOuter.trans houterRange)
  obtain ⟨energyConstant, henergyNonnegative, henergy⟩ :=
    exists_uniform_lifted_sheared_energy_and_source_L2 center data change hformula hforward hinverse
      hshear hmaps cutoff hcutoff hsupport hcutoffSource hnonempty drift regularizer forcing lift
      hdrift hregularizer hforcing hlift base hbase outerRadius
      (fun point hpoint => by
        have hpositive : 0 < point 0 := hpoint.2
        exact hone point (ball_subset_closedBall hpoint.1) hpositive.le)
  obtain ⟨constant, hconstant, hbootstrap⟩ :=
    exists_uniform_boundary_semilinear_firstJet_from_energy operator hoperator htransport hzeroth base hbase
      hradius hfirst hsecond hthird hfourth extension hextensionRegular hmixed
      (fun point _ => congrFun hprincipal point) inverse weight coordinateRegularizer coordinateForcing
      (lift ∘ parametrization) ellipticity coefficientBound energyConstant (Real.sqrt energyConstant)
      hellipticity hboundNonnegative henergyNonnegative (Real.sqrt_nonneg _)
      hinverseMetric hweight hcoordinateRegularizer hcoordinateForcing hliftCoordinate hcoercive
      hinverseBound hinverseDerivativeBound hweightBound hweightDerivativeBound
      hregularizerBound hregularizerDerivativeBound hforcingBound hforcingDerivativeBound
  refine ⟨constant, hconstant, ?_⟩
  intro function scale bound hbound hscale hscaleNonzero hfunction hequation hneumann hvalue
  let scalar := function ∘ parametrization
  let intrinsicSource := fun point =>
    data.regularizedLaplacianSource (fun other => function other + scale * lift other)
      drift (fun other => scale * regularizer other) (fun other => scale * forcing other) point +
        scale * data.laplacian lift point
  let actualSource := liftedShearedSource center data shear function drift regularizer forcing lift scale
  let coordinateSource := shiftedWeightedCoordinateSourceWithin outerDomain inverse weight
    coordinateRegularizer coordinateForcing (lift ∘ parametrization) scalar scale
  have hscalar : ContDiffOn ℝ 2 scalar outerDomain := by
    intro point hpoint
    have hnonnegative : 0 ≤ point 0 := hpoint.2
    have hregular := shearScalar_contDiffWithinAt_two center shear
      (BoundaryShear.boundaryCoefficient_normal 0 _) function
      (hshearRegular point hpoint.1 hnonnegative) (htarget point hpoint.1 hnonnegative)
      (hfunction point (houterSupport point hpoint.1 hnonnegative) hnonnegative)
    exact hregular.mono houterRange
  obtain ⟨hgradientEnergy, hsourceL2, hsourceSquare, hreflectedSource, _⟩ :=
    henergy function scale bound hbound hscale hfunction hequation hneumann hvalue
  change (∫ point in outerUpper, ‖gradient scalar point‖ ^ 2) ≤
    energyConstant * (1 + bound ^ 2) at hgradientEnergy
  change MemLp actualSource 2 (volume.restrict outerUpper) at hsourceL2
  change ‖hsourceL2.toLp actualSource‖ ^ 2 ≤ energyConstant * (1 + bound ^ 2) at hsourceSquare
  change MemLp (evenExtension 0 actualSource) 2 (volume.restrict (ball base outerRadius))
    at hreflectedSource
  have hgradientIntegrable :=
    (integrable_coordinate_gradient_and_hessian_on_upperHalfBall base outerRadius hbase houterRadius hscalar).1
  have hsourceUpperOuter : sourceUpper ⊆ outerUpper := by
    intro point hpoint
    exact ⟨ball_subset_ball hfourth.le hpoint.1, hpoint.2⟩
  have hinnerEnergy : (∫ point in sourceUpper, ‖gradient scalar point‖ ^ 2) ≤
      energyConstant * (1 + bound ^ 2) :=
    (integral_mono_measure (Measure.restrict_mono_set volume hsourceUpperOuter)
      (Eventually.of_forall fun _ => sq_nonneg _) hgradientIntegrable).trans hgradientEnergy
  have houterOpen : IsOpen outerUpper := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have houterUpperDomain : outerUpper ⊆ outerDomain := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    have hpositive : 0 < point 0 := hpoint.2
    exact hpositive.le
  have hsourceEqual : EqOn actualSource coordinateSource outerUpper := by
    intro point hpoint
    have hpositive : 0 < point 0 := hpoint.2
    have hdomain : outerDomain ∈ 𝓝 point :=
      Filter.mem_of_superset (houterOpen.mem_nhds hpoint) houterUpperDomain
    have hsourcePoint := hregion point hpoint.1 hpositive.le
    have htargetPoint : change point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
      apply hmaps
      refine ⟨hsourcePoint, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hpositive.le
    exact liftedShearedSource_eq_shiftedWeightedCoordinateSourceWithin center data shear
      (BoundaryShear.boundaryCoefficient_normal 0 _) change hformula hforward hinverse
      hdomain hsourcePoint hpositive
      ((hshearRegular point (ball_subset_closedBall hpoint.1) hpositive.le).differentiableAt (by norm_num))
      htargetPoint function drift regularizer forcing lift scale
      ((hfunction point (houterSupport point (ball_subset_closedBall hpoint.1) hpositive.le)
        hpositive.le).mdifferentiableAt (by norm_num))
      (hlift.mdifferentiableAt (by simp))
  have hsourceAE : actualSource =ᵐ[volume.restrict outerUpper] coordinateSource :=
    hsourceEqual.aeEq_restrict houterOpen.measurableSet
  have hcoordinateSource : MemLp coordinateSource 2 (volume.restrict outerUpper) := hsourceL2.ae_eq hsourceAE
  have hsourceClasses : hcoordinateSource.toLp coordinateSource = hsourceL2.toLp actualSource := by
    apply Lp.ext
    exact hcoordinateSource.coeFn_toLp.trans (hsourceAE.symm.trans hsourceL2.coeFn_toLp.symm)
  have hcoordinateSourceNorm : ‖hcoordinateSource.toLp coordinateSource‖ ≤
      Real.sqrt energyConstant * (1 + bound) := by
    rw [hsourceClasses]
    exact nonnegative_le_linear_of_square_bound _ energyConstant bound (norm_nonneg _)
      henergyNonnegative hbound hsourceSquare
  obtain ⟨_, hgradientL2⟩ := reflected_value_gradient_memLp_of_contDiffOn_closedHalfBall
    base hbase outerRadius houterRadius scalar (hscalar.of_le (by norm_num))
  have hneumannRegion (point : BoundaryPoint M)
      (hpointSource : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source)
      (hpointBall : (extChartAt (𝓡∂ 3) center.val) point.val ∈ ball base outerRadius) :
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0 := by
    apply hneumann point hpointSource
    have hpointTarget := (extChartAt (𝓡∂ 3) center.val).map_source
      (by simpa only [extChartAt_source] using hpointSource)
    have hpointRange := extChartAt_target_subset_range center.val hpointTarget
    have hnonnegative : 0 ≤ (extChartAt (𝓡∂ 3) center.val) point.val 0 := by
      simpa only [range_modelWithCornersEuclideanHalfSpace, Set.mem_ofPred_eq] using hpointRange
    exact houterSupport _ (ball_subset_closedBall hpointBall) hnonnegative
  have hweakActual : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      (evenExtension 0 actualSource) (evenExtension 0 scalar)
      (gradientExtension 0 (fun index => partialD index scalar)) := by
    exact sheared_scalar_localWeakSol center data change hformula hforward hinverse hshear hmaps
      base hbase outerRadius hregion function intrinsicSource
      (fun point hpoint hnonnegative =>
        hfunction point (houterSupport point (ball_subset_closedBall hpoint) hnonnegative) hnonnegative)
      (fun point hpoint hpositive =>
        hequation point (houterSupport point (ball_subset_closedBall hpoint) hpositive.le) hpositive)
      hneumannRegion extension operator hprincipal htransport hzeroth hextension hgradientL2 hreflectedSource
  have hweakCoordinate : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      (evenExtension 0 coordinateSource) (evenExtension 0 scalar)
      (gradientExtension 0 (fun index => partialD index scalar)) :=
    localWeakSol_congr_representatives operator EventuallyEq.rfl
      (evenExtension_congr_of_eqOn_upperHalfBall base hbase outerRadius hsourceEqual)
      (fun _ => EventuallyEq.rfl) hweakActual
  exact hbootstrap scalar scale bound hbound hscale hscalar
    (fun point hpoint => mul_ne_zero hscaleNonzero (hregularizerNonzero point hpoint))
    (fun point hpoint hnonnegative =>
      hvalue point (houterSupport point (ball_subset_closedBall hpoint) hnonnegative) hnonnegative)
    hinnerEnergy hcoordinateSource hcoordinateSourceNorm hweakCoordinate

end

end JSPPenrose.BoundaryPoint
