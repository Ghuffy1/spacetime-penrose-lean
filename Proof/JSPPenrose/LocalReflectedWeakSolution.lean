/-
Adapted from ReflectedScalarWeakSolution.lean to allow the principal
coefficient identity only on the ball used by every test function.
-/

module

public import JSPPenrose.ReflectedScalarWeakSolution

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ}

/-- A local half-space residual gives a reflected local weak solution.
All integrability needed to separate the residual into its terms is explicit. -/
theorem localWeakSol_reflected_of_local_residual (normal : Fin dimension) (radius : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (gradient : Fin dimension → CoordinateSpace dimension → ℝ)
    (function source : CoordinateSpace dimension → ℝ)
    (operator : FullEllipticOp dimension)
    (hprincipal : ∀ point ∈ Metric.ball base radius, ∀ row column,
      operator.a point row column = reflectedMatrix normal matrix point row column)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hgradient : ∀ index, MemLp (gradientExtension normal gradient index) 2
      (volume.restrict (Metric.ball base radius)))
    (hflux : ∀ column, IntegrableOn (fun point => ∑ row, matrix point row column * gradient row point)
      (Metric.ball base radius ∩ upperHalfSpace normal) volume)
    (hsource : IntegrableOn source
      (Metric.ball base radius ∩ upperHalfSpace normal) volume)
    (hresidual : ∀ test : CoordinateSpace dimension → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ Metric.ball base radius →
      (∫ point in upperHalfSpace normal,
        (∑ column, (∑ row, matrix point row column * gradient row point) * partialD column test point) -
          source point * test point) = 0) :
    LocalWeakSol (Metric.ball base radius)
      operator.a operator.b operator.c (evenExtension normal source)
      (evenExtension normal function) (gradientExtension normal gradient) := by
  let region : Set (CoordinateSpace dimension) := Metric.ball base radius
  let flux : Fin dimension → CoordinateSpace dimension → ℝ :=
    fun column point => ∑ row, matrix point row column * gradient row point
  let localizedFlux : Fin dimension → CoordinateSpace dimension → ℝ :=
    fun column => region.indicator (flux column)
  let localizedSource : CoordinateSpace dimension → ℝ := region.indicator source
  have hregion : MeasurableSet region := Metric.isOpen_ball.measurableSet
  have hlocalizedFlux (column : Fin dimension) :
      IntegrableOn (localizedFlux column) (upperHalfSpace normal) volume := by
    apply (integrableOn_indicator_iff hregion.nullMeasurableSet).mpr
    exact hflux column
  have hlocalizedSource : IntegrableOn localizedSource (upperHalfSpace normal) volume :=
    (integrableOn_indicator_iff hregion.nullMeasurableSet).mpr hsource
  have hneumann : ∀ test : CoordinateSpace dimension → ℝ, IsTest region test →
      (∑ column, ∫ point in upperHalfSpace normal,
        localizedFlux column point * partialDerivative column test point) =
        ∫ point in upperHalfSpace normal, localizedSource point * test point := by
    intro test htest
    have htestDerivative (column : Fin dimension) : Continuous (partialDerivative column test) :=
      (htest.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have htestDerivativeSupport (column : Fin dimension) : HasCompactSupport (partialDerivative column test) :=
      htest.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single column 1)
    have hterms (column : Fin dimension) : IntegrableOn
        (fun point => localizedFlux column point * partialDerivative column test point)
        (upperHalfSpace normal) volume :=
      integrable_mul_test (hlocalizedFlux column) (htestDerivative column) (htestDerivativeSupport column)
    have hsourceTerm : IntegrableOn (fun point => localizedSource point * test point)
        (upperHalfSpace normal) volume :=
      integrable_mul_test hlocalizedSource htest.1.continuous htest.2.1
    have hdefectEqual (point : CoordinateSpace dimension) :
        (∑ column, localizedFlux column point * partialDerivative column test point) -
          localizedSource point * test point =
        (∑ column, flux column point * partialD column test point) - source point * test point := by
      by_cases hpoint : point ∈ region
      · simp only [localizedFlux, localizedSource, Set.indicator_of_mem hpoint]
        rfl
      · have hnot : point ∉ tsupport test := fun h => hpoint (htest.2.2 h)
        have htestZero : test point = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hderivativeZero (column : Fin dimension) : partialD column test point = 0 := by
          unfold partialD
          rw [fderiv_of_notMem_tsupport ℝ hnot]
          simp
        have hderivativeZero' (column : Fin dimension) : partialDerivative column test point = 0 :=
          hderivativeZero column
        simp only [hderivativeZero, hderivativeZero', htestZero, mul_zero,
          Finset.sum_const_zero, sub_self]
    have hzero : (∫ point in upperHalfSpace normal,
        (∑ column, localizedFlux column point * partialDerivative column test point) -
          localizedSource point * test point) = 0 := by
      rw [show (fun point => (∑ column, localizedFlux column point * partialDerivative column test point) -
          localizedSource point * test point) =
        (fun point => (∑ column, flux column point * partialD column test point) - source point * test point) from
          funext hdefectEqual]
      exact hresidual test htest.1 htest.2.1 htest.2.2
    rw [integral_sub (integrable_finsetSum _ (fun column _ => hterms column)) hsourceTerm,
      integral_finsetSum _ (fun column _ => hterms column)] at hzero
    exact sub_eq_zero.mp hzero
  intro test htest hsupport hsubset
  have hweak := neumann_flux_weakForm_reflection normal
    (domain := region)
    (fun point hpoint => by
      simpa only [region, Metric.mem_ball, reflection_dist_center normal base hbase] using hpoint)
    localizedFlux localizedSource hlocalizedFlux hlocalizedSource hneumann test
    ⟨htest, hsupport, hsubset⟩
  have hfluxIdentity (column : Fin dimension) :
      signedExtension normal (reflectionSign normal column) (localizedFlux column) =
      region.indicator (fun point => ∑ row, operator.a point row column *
        gradientExtension normal gradient row point) := by
    change signedExtension normal (reflectionSign normal column) (region.indicator (flux column)) = _
    rw [signedExtension_indicator_ball normal (reflectionSign normal column) radius base hbase]
    funext point
    by_cases hpoint : point ∈ region
    · rw [Set.indicator_of_mem hpoint, Set.indicator_of_mem hpoint]
      rw [← reflectedMatrix_mul_gradient normal matrix gradient point column]
      exact Finset.sum_congr rfl fun row _ => by rw [hprincipal point hpoint row column]
    · rw [Set.indicator_of_notMem hpoint, Set.indicator_of_notMem hpoint]
  have hsourceIdentity : evenExtension normal localizedSource =
      region.indicator (evenExtension normal source) :=
    signedExtension_indicator_ball normal 1 radius base hbase source
  have hterm (row column : Fin dimension) : IntegrableOn
      (fun point => operator.a point row column * gradientExtension normal gradient row point *
        partialD column test point) region volume := by
    have hproduct : MemLp
        (fun point => operator.a point row column * gradientExtension normal gradient row point) 2
        (volume.restrict region) := by
      have hcoeff : MemLp (fun point => operator.a point row column) ∞ (volume.restrict region) :=
        memLp_top_of_bound ((operator.measurable row column).aestronglyMeasurable)
          operator.Λ ((ae_restrict_of_ae (operator.bdd row column)).mono fun point hpoint => by
            simpa only [Real.norm_eq_abs] using hpoint)
      exact hcoeff.mul (hgradient row)
    have hpartial : MemLp (partialD column test) 2 (volume.restrict region) :=
      (((htest.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hsupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single column 1))).restrict region
    exact hproduct.integrable_mul hpartial
  have hfluxIntegrals (column : Fin dimension) :
      (∫ point, signedExtension normal (reflectionSign normal column)
        (localizedFlux column) point * partialDerivative column test point) =
      ∑ row, ∫ point in region, operator.a point row column *
        gradientExtension normal gradient row point * partialD column test point := by
    rw [hfluxIdentity]
    have hproductEqual :
        (fun point => region.indicator
          (fun other => ∑ row, operator.a other row column * gradientExtension normal gradient row other)
            point * partialDerivative column test point) =
        region.indicator (fun point => (∑ row, operator.a point row column *
          gradientExtension normal gradient row point) * partialD column test point) := by
      funext point
      by_cases hpoint : point ∈ region <;> simp [hpoint, partialDerivative, partialD]
    rw [hproductEqual, integral_indicator hregion]
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum _ (fun row _ => hterm row column)
  have hsourceIntegral : (∫ point, evenExtension normal localizedSource point * test point) =
      ∫ point in region, evenExtension normal source point * test point := by
    rw [hsourceIdentity]
    have hproductEqual : (fun point => region.indicator (evenExtension normal source) point * test point) =
        region.indicator (fun point => evenExtension normal source point * test point) := by
      funext point
      by_cases hpoint : point ∈ region <;> simp [hpoint]
    rw [hproductEqual, integral_indicator hregion]
  simp_rw [hfluxIntegrals] at hweak
  rw [hsourceIntegral, Finset.sum_comm] at hweak
  simpa only [htransport, hzeroth, zero_mul, integral_zero, Finset.sum_const_zero, add_zero] using hweak


end JSPPenrose.NeumannReflection
