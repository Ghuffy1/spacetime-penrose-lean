module

public import JSPPenrose.ArtificialSphereSemilinearC2
public import JSPPenrose.ClassicalEquationOfWeak
public import JSPPenrose.InteriorC1ToC2
public import JSPPenrose.LocalScalarComparison
public import JSPPenrose.RegularizedExteriorBarrier

/-!
A C2 representative of the actual odd weak solution satisfies the
coordinate equation pointwise on the upper side. Its derivative is
identified by uniqueness of weak derivatives. Pulling the representative
back through the chart and adding the prescribed lift gives the intrinsic
regularized equation, with the lift Laplacian canceled exactly once.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

theorem weak_gradient_eq_classical_of_C1_representative
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (value : SpatialPoint → ℝ) (derivative : SpatialIndex → SpatialPoint → ℝ)
    (hweak : HasWeakGradOn region value derivative)
    (hderivative : ∀ direction, LocallyIntegrableOn (derivative direction) region volume)
    (representative : SpatialPoint → ℝ) (hC1 : ContDiffOn ℝ 1 representative region)
    (hvalue : value =ᵐ[volume.restrict region] representative) :
    ∀ direction, derivative direction =ᵐ[volume.restrict region] partialD direction representative := by
  have hweakRepresentative := hweak.congr_ae hvalue (fun _ => EventuallyEq.rfl)
  have hclassical := hasWeakGradOn_of_coordinate_contDiffOn hregion hC1
  intro direction
  have hpartialContinuous : ContinuousOn (partialD direction representative) region :=
    (hC1.continuousOn_fderiv_of_isOpen hregion le_rfl).clm_apply continuousOn_const
  exact HasWeakDerivAlong.ae_eq hregion (hderivative direction)
    (hpartialContinuous.locallyIntegrableOn hregion.measurableSet)
    ((hasWeakGradOn_iff.mp hweakRepresentative) direction)
    ((hasWeakGradOn_iff.mp hclassical) direction)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem coordinate_equation_of_actual_odd_semilinear_solution
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M)
    {radius outerRadius : ℝ} (hradii : radius ≤ outerRadius)
    (htarget : openUpperHalfBall 0 (0 : SpatialPoint) radius ⊆ chart.chart.target)
    (operator : FullEllipticOp 3)
    (hprincipal : ∀ point ∈ ball (0 : SpatialPoint) outerRadius,
      operator.a point = reflectedMatrix 0
        (transposedWeightedInverseMetric (chart.metricInCoordinates data)) point)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) solution source)
    (hsourceFormula : (source : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
        signedExtension 0 (-1) (fun point => chart.volumeDensity data point *
          (drift (chart.chart.symm point) * RegularizedNorm.metricValue
            (coordinatePrincipal (chart.metricInCoordinates data) point)
            (WithLp.toLp 2 (fun direction => solution direction.succ point) +
              gradient (lift ∘ chart.chart.symm) point)
            (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point))))
    (representative : SpatialPoint → ℝ)
    (hC2 : ContDiffOn ℝ 2 representative (openUpperHalfBall 0 (0 : SpatialPoint) radius))
    (hvalue : (solution 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)] representative) :
    (∀ direction, (solution direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)] partialD direction representative) ∧
    ∀ point ∈ openUpperHalfBall 0 (0 : SpatialPoint) radius,
      -coordinateLaplacian (chart.metricInCoordinates data) representative point =
        drift (chart.chart.symm point) * RegularizedNorm.metricValue
          (coordinatePrincipal (chart.metricInCoordinates data) point)
          (gradient representative point + gradient (lift ∘ chart.chart.symm) point)
          (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) := by
  let region := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  let metric := chart.metricInCoordinates data
  let coordinateSource := fun point => drift (chart.chart.symm point) *
    RegularizedNorm.metricValue (coordinatePrincipal metric point)
      (gradient representative point + gradient (lift ∘ chart.chart.symm) point)
      (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point)
  have hopen : IsOpen region := isOpen_openUpperHalfBall 0 0 radius
  have hsubset : region ⊆ ball (0 : SpatialPoint) outerRadius :=
    inter_subset_left.trans (ball_subset_ball hradii)
  have hweak : HasWeakGradOn region (solution 0) (fun direction => solution direction.succ) :=
    (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hsolution.1).mono hsubset
  have hderivative (direction : SpatialIndex) :
      LocallyIntegrableOn (solution direction.succ : SpatialPoint → ℝ) region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (((Lp.memLp (solution direction.succ)).mono_measure
        (Measure.restrict_mono hsubset le_rfl)).locallyIntegrable (by norm_num))
  have hgradient := weak_gradient_eq_classical_of_C1_representative hopen
    (solution 0) (fun direction => solution direction.succ) hweak hderivative
    representative (hC2.of_le (by norm_num)) hvalue
  have hvector : (fun point => WithLp.toLp 2 (fun direction => solution direction.succ point))
      =ᵐ[volume.restrict region] gradient representative := by
    filter_upwards [ae_all_iff.mpr hgradient] with point hpoint
    ext direction
    exact (hpoint direction).trans (gradient_coordinate_apply representative point direction).symm
  have hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      fun point => chart.volumeDensity data point * coordinateSource point := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hsourceFormula,
      hvector, ae_restrict_mem hopen.measurableSet] with point hformula hgradientPoint hpoint
    rw [hformula, signedExtension_of_nonneg 0 (-1) _ hpoint.2.le, hgradientPoint]
  have hplain : LocalWeakSol (ball (0 : SpatialPoint) outerRadius) operator.a operator.b operator.c
      source (solution 0) (fun direction => solution direction.succ) :=
    (isLocalWeakSolution_iff_localWeakSol operator hsolution.1
      EventuallyEq.rfl (fun _ => EventuallyEq.rfl) EventuallyEq.rfl).mp hsolution
  have hplainRepresentative : LocalWeakSol region operator.a operator.b operator.c
      (fun point => chart.volumeDensity data point * coordinateSource point)
      representative (fun direction => partialD direction representative) :=
    JSPPenrose.localWeakSol_congr_representatives operator hvalue hsource hgradient
      (WeakComparison.localWeakSol_restrict hsubset hplain)
  have hprincipalUpper : EqOn operator.a (weightedInverseMetric metric) region := by
    intro point hpoint
    rw [hprincipal point (hsubset hpoint)]
    ext row column
    change signedExtension 0 (reflectionSign 0 row * reflectionSign 0 column)
      (fun other => transposedWeightedInverseMetric metric other row column) point = _
    rw [signedExtension_of_nonneg 0 _ _ hpoint.2.le,
      transposedWeightedInverseMetric_eq (chart.metricInCoordinates_posDef data (htarget hpoint))]
  have hmetricWeak : LocalWeakSol region (weightedInverseMetric metric) (fun _ _ => 0) (fun _ => 0)
      (fun point => chart.volumeDensity data point * coordinateSource point)
      representative (fun direction => partialD direction representative) :=
    localWeakSol_congr_principal_source hopen.measurableSet operator.a (weightedInverseMetric metric)
      _ _ representative _ hprincipalUpper (fun _ _ => rfl)
      (by simpa only [htransport, hzeroth] using hplainRepresentative)
  have hmetric : ContDiffOn ℝ ∞ metric region := fun point hpoint =>
    (chart.metricInCoordinates_contDiffAt data (htarget hpoint)).contDiffWithinAt
  have hcoordinateScalar (function : M → ℝ) (hfunction : Continuous function) :
      ContinuousOn (function ∘ chart.chart.symm) region :=
    hfunction.continuousOn.comp (chart.chart.continuousOn_symm.mono htarget) (fun _ _ => mem_univ _)
  have hgradientContinuous : ContinuousOn (gradient representative) region :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hC2.continuousOn_fderiv_of_isOpen hopen (by norm_num))
  have hshiftContinuous : ContinuousOn (gradient (lift ∘ chart.chart.symm)) region := by
    intro point hpoint
    have hscalar := chart.scalar_contDiffAt lift hlift (htarget hpoint)
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp
      (hscalar.continuousAt_fderiv (by simp))).continuousWithinAt
  have hinverseContinuous : ContinuousOn (fun point => (metric point)⁻¹) region := by
    intro point hpoint
    exact (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
      (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
  have hcoefficientContinuous : ContinuousOn (coordinatePrincipal metric) region :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hinverseContinuous
  have hvectorContinuous := hgradientContinuous.add hshiftContinuous
  have hquadraticContinuous : ContinuousOn (fun point =>
      ⟪coordinatePrincipal metric point
        (gradient representative point + gradient (lift ∘ chart.chart.symm) point),
        gradient representative point + gradient (lift ∘ chart.chart.symm) point⟫) region :=
    (hcoefficientContinuous.clm_apply hvectorContinuous).inner hvectorContinuous
  have hsourceContinuous : ContinuousOn coordinateSource region :=
    ((hcoordinateScalar drift hdrift).mul
      ((hquadraticContinuous.add ((hcoordinateScalar regularizer hregularizer).pow 2)).sqrt)).add
        (hcoordinateScalar forcing hforcing)
  exact ⟨hgradient, coordinate_equation_of_localWeakSol hopen metric representative coordinateSource
    hmetric (chart.metricInCoordinates_symmetric data)
    (fun point hp => (chart.metricInCoordinates_posDef data (htarget hp)).det_pos)
    hC2 hsourceContinuous hmetricWeak⟩

theorem intrinsic_total_equation_of_coordinate_correction
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M)
    (region : Set SpatialPoint) (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    (representative : SpatialPoint → ℝ) (hC2 : ContDiffOn ℝ 2 representative region)
    (drift regularizer forcing lift : M → ℝ)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hequation : ∀ point ∈ region,
      -coordinateLaplacian (chart.metricInCoordinates data) representative point =
        drift (chart.chart.symm point) * RegularizedNorm.metricValue
          (coordinatePrincipal (chart.metricInCoordinates data) point)
          (gradient representative point + gradient (lift ∘ chart.chart.symm) point)
          (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) +
            data.laplacian lift (chart.chart.symm point)) :
    let correction := representative ∘ chart.chart
    let total := fun point => correction point + lift point
    ∀ point ∈ region,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 correction (chart.chart.symm point) ∧
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 total (chart.chart.symm point) ∧
      -data.laplacian total (chart.chart.symm point) =
        data.regularizedLaplacianSource total drift regularizer forcing (chart.chart.symm point) := by
  dsimp only
  let correction := representative ∘ chart.chart
  let total := fun point => correction point + lift point
  have hpullback : EqOn (correction ∘ chart.chart.symm) representative chart.chart.target := by
    intro point hpoint
    change representative (chart.chart (chart.chart.symm point)) = representative point
    rw [chart.chart.right_inv hpoint]
  intro point hpoint
  have htargetPoint := htarget hpoint
  have hcoordinate : (correction ∘ chart.chart.symm) =ᶠ[𝓝 point] representative :=
    Filter.eventuallyEq_of_mem (chart.chart.open_target.mem_nhds htargetPoint) hpullback
  have hcorrectionCoordinate : ContDiffAt ℝ 2 (correction ∘ chart.chart.symm) point :=
    (hC2.contDiffAt (hregion.mem_nhds hpoint)).congr_of_eventuallyEq hcoordinate
  have hcorrection : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 correction (chart.chart.symm point) :=
    chart.scalar_contMDiffAt_of_coordinate_contDiffAt correction htargetPoint hcorrectionCoordinate
  have hliftAt : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 lift (chart.chart.symm point) :=
    (hlift.contMDiffAt (x := chart.chart.symm point)).of_le (by norm_num)
  have htotal : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 total (chart.chart.symm point) :=
    hcorrection.add hliftAt
  have hliftCoordinate := chart.scalar_contDiffAt lift hlift htargetPoint
  have hgradientCorrection : gradient (correction ∘ chart.chart.symm) point = gradient representative point := by
    unfold gradient
    rw [hcoordinate.fderiv_eq]
  have hgradientTotal : gradient (total ∘ chart.chart.symm) point =
      gradient representative point + gradient (lift ∘ chart.chart.symm) point := by
    change (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ ((correction ∘ chart.chart.symm) + (lift ∘ chart.chart.symm)) point) = _
    rw [fderiv_add (hcorrectionCoordinate.differentiableAt (by norm_num))
      (hliftCoordinate.differentiableAt (by simp)), map_add]
    exact congrArg (fun vector => vector + gradient (lift ∘ chart.chart.symm) point) hgradientCorrection
  have hnorm := chart.gradientNorm_sq_eq_coordinate_inner_at data total htargetPoint
    (htotal.mdifferentiableAt (by norm_num))
  have hsource : data.regularizedLaplacianSource total drift regularizer forcing (chart.chart.symm point) =
      drift (chart.chart.symm point) * RegularizedNorm.metricValue
        (coordinatePrincipal (chart.metricInCoordinates data) point)
        (gradient representative point + gradient (lift ∘ chart.chart.symm) point)
        (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) := by
    unfold SmoothInitialData.regularizedLaplacianSource SmoothInitialData.regularizedGradientNorm
      RegularizedNorm.metricValue
    rw [hnorm, hgradientTotal]
  have hlaplacianCorrection : data.laplacian correction (chart.chart.symm point) =
      coordinateLaplacian (chart.metricInCoordinates data) representative point := by
    rw [chart.laplacian_eq_coordinates_of_contMDiffAt_two data correction htargetPoint hcorrection]
    exact coordinateLaplacian_congr_of_eventuallyEq _ hcoordinate
  have hsub : (fun other => total other - lift other) = correction := by
    funext other
    change (correction other + lift other) - lift other = correction other
    ring
  have hlaplacianTotal := data.laplacian_sub_at total lift (chart.chart.symm point) htotal hliftAt
  rw [hsub, hlaplacianCorrection] at hlaplacianTotal
  refine ⟨hcorrection, htotal, ?_⟩
  rw [hsource]
  linarith [hequation point hpoint]

theorem intrinsic_total_equation_of_actual_odd_solution
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M)
    {radius outerRadius : ℝ} (hradii : radius ≤ outerRadius)
    (htarget : openUpperHalfBall 0 (0 : SpatialPoint) radius ⊆ chart.chart.target)
    (operator : FullEllipticOp 3)
    (hprincipal : ∀ point ∈ ball (0 : SpatialPoint) outerRadius,
      operator.a point = reflectedMatrix 0
        (transposedWeightedInverseMetric (chart.metricInCoordinates data)) point)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) solution source)
    (hsourceFormula : (source : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
        signedExtension 0 (-1) (fun point => chart.volumeDensity data point *
          (drift (chart.chart.symm point) * RegularizedNorm.metricValue
            (coordinatePrincipal (chart.metricInCoordinates data) point)
            (WithLp.toLp 2 (fun direction => solution direction.succ point) +
              gradient (lift ∘ chart.chart.symm) point)
            (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) +
              data.laplacian lift (chart.chart.symm point))))
    (representative : SpatialPoint → ℝ)
    (hC2 : ContDiffOn ℝ 2 representative (openUpperHalfBall 0 (0 : SpatialPoint) radius))
    (hvalue : (solution 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)] representative) :
    let correction := representative ∘ chart.chart
    let total := fun point => correction point + lift point
    ∀ point ∈ openUpperHalfBall 0 (0 : SpatialPoint) radius,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 correction (chart.chart.symm point) ∧
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 total (chart.chart.symm point) ∧
      -data.laplacian total (chart.chart.symm point) =
        data.regularizedLaplacianSource total drift regularizer forcing (chart.chart.symm point) := by
  let totalForcing := fun point => forcing point + data.laplacian lift point
  have htotalForcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ totalForcing :=
    hforcing.add (fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point)))
  have hformula : (source : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
        signedExtension 0 (-1) (fun point => chart.volumeDensity data point *
          (drift (chart.chart.symm point) * RegularizedNorm.metricValue
            (coordinatePrincipal (chart.metricInCoordinates data) point)
            (WithLp.toLp 2 (fun direction => solution direction.succ point) +
              gradient (lift ∘ chart.chart.symm) point)
            (regularizer (chart.chart.symm point)) + totalForcing (chart.chart.symm point))) := by
    simpa only [totalForcing, add_assoc] using hsourceFormula
  obtain ⟨_hgradient, hequation⟩ := coordinate_equation_of_actual_odd_semilinear_solution data chart
    hradii htarget operator hprincipal htransport hzeroth drift regularizer totalForcing lift
    hdrift hregularizer htotalForcing.continuous hlift solution source hsolution hformula representative hC2 hvalue
  apply intrinsic_total_equation_of_coordinate_correction data chart
    (openUpperHalfBall 0 (0 : SpatialPoint) radius) (isOpen_openUpperHalfBall 0 0 radius)
    htarget representative hC2 drift regularizer forcing lift hlift
  intro point hpoint
  simpa only [totalForcing, add_assoc] using hequation point hpoint

theorem intrinsic_total_equation_of_matching_representative
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M)
    {radius outerRadius : ℝ} (hradii : radius ≤ outerRadius)
    (htarget : openUpperHalfBall 0 (0 : SpatialPoint) radius ⊆ chart.chart.target)
    (operator : FullEllipticOp 3)
    (hprincipal : ∀ point ∈ ball (0 : SpatialPoint) outerRadius,
      operator.a point = reflectedMatrix 0
        (transposedWeightedInverseMetric (chart.metricInCoordinates data)) point)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (drift regularizer forcing lift scalar : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) solution source)
    (hsourceFormula : (source : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
        signedExtension 0 (-1) (fun point => chart.volumeDensity data point *
          (drift (chart.chart.symm point) * RegularizedNorm.metricValue
            (coordinatePrincipal (chart.metricInCoordinates data) point)
            (WithLp.toLp 2 (fun direction => solution direction.succ point) +
              gradient (lift ∘ chart.chart.symm) point)
            (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) +
              data.laplacian lift (chart.chart.symm point))))
    (representedValue : SpatialPoint → ℝ)
    (hsolutionValue : (solution 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)] representedValue)
    (hscalarValue : scalar ∘ chart.chart.symm
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)] representedValue)
    (hscalarC2 : ContDiffOn ℝ 2 (scalar ∘ chart.chart.symm)
      (openUpperHalfBall 0 (0 : SpatialPoint) radius)) :
    ∀ point ∈ openUpperHalfBall 0 (0 : SpatialPoint) radius,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 scalar (chart.chart.symm point) ∧
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (fun other => scalar other + lift other) (chart.chart.symm point) ∧
      -data.laplacian (fun other => scalar other + lift other) (chart.chart.symm point) =
        data.regularizedLaplacianSource (fun other => scalar other + lift other)
          drift regularizer forcing (chart.chart.symm point) := by
  have hvalue := hsolutionValue.trans hscalarValue.symm
  have hlocal := intrinsic_total_equation_of_actual_odd_solution data chart hradii htarget operator
    hprincipal htransport hzeroth drift regularizer forcing lift hdrift hregularizer hforcing hlift
    solution source hsolution hsourceFormula (scalar ∘ chart.chart.symm) hscalarC2 hvalue
  let localScalar := (scalar ∘ chart.chart.symm) ∘ chart.chart
  let localTotal := fun other => localScalar other + lift other
  intro point hpoint
  have hsourcePoint := chart.chart.map_target (htarget hpoint)
  have hlocalScalar : scalar =ᶠ[𝓝 (chart.chart.symm point)] localScalar := by
    filter_upwards [chart.chart.open_source.mem_nhds hsourcePoint] with other hother
    change scalar other = scalar (chart.chart.symm (chart.chart other))
    rw [chart.chart.left_inv hother]
  have hlocalTotal : (fun other => scalar other + lift other)
      =ᶠ[𝓝 (chart.chart.symm point)] localTotal := by
    filter_upwards [hlocalScalar] with other hother
    exact congrArg (fun value => value + lift other) hother
  obtain ⟨hcorrection, htotal, hequation⟩ := hlocal point hpoint
  refine ⟨hcorrection.congr_of_eventuallyEq hlocalScalar,
    htotal.congr_of_eventuallyEq hlocalTotal, ?_⟩
  rw [data.laplacian_eq_of_eventuallyEq hlocalTotal htotal]
  have hsourceEq : data.regularizedLaplacianSource (fun other => scalar other + lift other)
      drift regularizer forcing (chart.chart.symm point) =
        data.regularizedLaplacianSource localTotal drift regularizer forcing (chart.chart.symm point) := by
    simp only [SmoothInitialData.regularizedLaplacianSource,
      data.regularizedGradientNorm_eq_of_eventuallyEq regularizer hlocalTotal]
  rw [hsourceEq]
  exact hequation

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
