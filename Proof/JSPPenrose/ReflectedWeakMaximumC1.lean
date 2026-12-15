module

public import JSPPenrose.WeakDriftLinearization
public import JSPPenrose.EvenReflectionC1
public import JSPPenrose.ReflectedScalarWeakSolution

/-!
The upper-half weak Neumann equation reflects to a genuine homogeneous
drift equation. The source is the density-weighted metric gradient norm.
The even C1 reflection and the weak strong maximum principle then show
constancy when a maximum is attained on the interface.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace JSPPenrose.WeakComparison

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

def reflectedMetricOperator (normal : SpatialIndex)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (point : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  if 0 ≤ point normal then coefficient point else
    (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((coefficient (reflection normal point)).comp
        (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap)

def reflectedGradientVector (normal : SpatialIndex)
    (gradient : SpatialPoint → SpatialPoint) (point : SpatialPoint) : SpatialPoint :=
  if 0 ≤ point normal then gradient point
  else reflection normal (gradient (reflection normal point))

theorem reflectedGradientVector_apply (normal index : SpatialIndex)
    (gradient : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    reflectedGradientVector normal gradient point index =
      gradientExtension normal (fun coordinate location => gradient location coordinate) index point := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [reflectedGradientVector, ite_eq_left hpoint, gradientExtension,
      signedExtension_of_nonneg normal _ _ hpoint]
  · simp only [reflectedGradientVector, ite_eq_right hpoint, gradientExtension,
      signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint), reflection_apply]

theorem reflectedMetricOperator_measurable (normal : SpatialIndex)
    {coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint}
    (hcoefficient : Measurable coefficient) : Measurable (reflectedMetricOperator normal coefficient) := by
  have hconjugate : Continuous (fun value : SpatialPoint →L[ℝ] SpatialPoint =>
      (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (value.comp (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap)) := by
    fun_prop
  exact Measurable.ite (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
    hcoefficient (hconjugate.measurable.comp (hcoefficient.comp (reflection normal).continuous.measurable))

theorem reflectedGradientVector_measurable (normal : SpatialIndex)
    {gradient : SpatialPoint → SpatialPoint} (hgradient : Measurable gradient) :
    Measurable (reflectedGradientVector normal gradient) :=
  Measurable.ite (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
    hgradient ((reflection normal).continuous.measurable.comp
      (hgradient.comp (reflection normal).continuous.measurable))

theorem signedExtension_measurable (normal : SpatialIndex) (sign : ℝ)
    {function : SpatialPoint → ℝ} (hfunction : Measurable function) :
    Measurable (signedExtension normal sign function) :=
  Measurable.ite (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
    hfunction (measurable_const.mul (hfunction.comp (reflection normal).continuous.measurable))

theorem reflected_metric_source
    (normal : SpatialIndex) (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight : SpatialPoint → ℝ) (gradient : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    evenExtension normal (fun location => weight location *
      Real.sqrt (⟪coefficient location (gradient location), gradient location⟫)) point =
      evenExtension normal weight point * Real.sqrt
        (⟪reflectedMetricOperator normal coefficient point (reflectedGradientVector normal gradient point),
          reflectedGradientVector normal gradient point⟫) := by
  by_cases hpoint : 0 ≤ point normal
  · simp [evenExtension, signedExtension_of_nonneg normal _ _ hpoint,
      reflectedMetricOperator, reflectedGradientVector, hpoint]
  · have hnegative := lt_of_not_ge hpoint
    simp only [evenExtension, signedExtension_of_neg normal _ _ hnegative,
      one_mul, reflectedMetricOperator, reflectedGradientVector, ite_eq_right hpoint,
      ContinuousLinearMap.comp_apply]
    change _ = weight (reflection normal point) * Real.sqrt
      (⟪reflection normal (coefficient (reflection normal point)
          (reflection normal (reflection normal (gradient (reflection normal point))))),
        reflection normal (gradient (reflection normal point))⟫)
    rw [reflection_involutive, (reflection normal).inner_map_map]

theorem reflected_metric_bounds
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight : SpatialPoint → ℝ) (gradient : SpatialPoint → SpatialPoint)
    (ellipticity coefficientBound weightBound : ℝ)
    (hcoefficient : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal →
      ‖coefficient point‖ ≤ coefficientBound)
    (hweight : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal → |weight point| ≤ weightBound)
    (hcoercive : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal →
      ellipticity * ‖gradient point‖ ^ 2 ≤ ⟪coefficient point (gradient point), gradient point⟫) :
    ∀ point ∈ Metric.ball base radius,
      ellipticity * ‖reflectedGradientVector normal gradient point‖ ^ 2 ≤
        ⟪reflectedMetricOperator normal coefficient point (reflectedGradientVector normal gradient point),
          reflectedGradientVector normal gradient point⟫ ∧
      ‖reflectedMetricOperator normal coefficient point‖ ≤ coefficientBound ∧
      |evenExtension normal weight point| ≤ weightBound := by
  intro point hpoint
  by_cases hnonnegative : 0 ≤ point normal
  · simpa only [reflectedGradientVector, reflectedMetricOperator, ite_eq_left hnonnegative,
      evenExtension, signedExtension_of_nonneg normal _ _ hnonnegative] using
      And.intro (hcoercive point hpoint hnonnegative)
        (And.intro (hcoefficient point hpoint hnonnegative) (hweight point hpoint hnonnegative))
  · have hnegative := lt_of_not_ge hnonnegative
    have hreflectedBall : reflection normal point ∈ Metric.ball base radius := by
      simpa only [Metric.mem_ball, reflection_dist_center normal base hbase] using hpoint
    have hreflectedNormal : 0 ≤ (reflection normal point) normal := by
      rw [reflection_apply_normal]
      linarith
    have hprincipalNorm : ‖reflectedMetricOperator normal coefficient point‖ ≤
        ‖coefficient (reflection normal point)‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro vector
      simp only [reflectedMetricOperator, ite_eq_right hnonnegative, ContinuousLinearMap.comp_apply]
      change ‖reflection normal (coefficient (reflection normal point) (reflection normal vector))‖ ≤ _
      rw [(reflection normal).norm_map]
      exact ((coefficient (reflection normal point)).le_opNorm _).trans_eq
        (by rw [(reflection normal).norm_map])
    refine ⟨?_, hprincipalNorm.trans (hcoefficient _ hreflectedBall hreflectedNormal), ?_⟩
    · simp only [reflectedGradientVector, reflectedMetricOperator, ite_eq_right hnonnegative,
        ContinuousLinearMap.comp_apply]
      change ellipticity * ‖reflection normal (gradient (reflection normal point))‖ ^ 2 ≤
        ⟪reflection normal (coefficient (reflection normal point)
          (reflection normal (reflection normal (gradient (reflection normal point))))),
          reflection normal (gradient (reflection normal point))⟫
      rw [reflection_involutive, (reflection normal).inner_map_map, (reflection normal).norm_map]
      exact hcoercive _ hreflectedBall hreflectedNormal
    · simpa only [evenExtension, signedExtension_of_neg normal _ _ hnegative, one_mul] using
        hweight _ hreflectedBall hreflectedNormal

/-- A weak upper-half Neumann equation with the metric-gradient source,
including tests meeting the interface, forces a C1 solution attaining its
maximum on that interface to be constant in the reflected ball. -/
theorem reflected_metric_weak_strong_maximum
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius : ℝ} (hradius : 0 < radius)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (hprincipal : operator.a = reflectedMatrix normal matrix)
    (htransport : operator.b = fun _ _ => 0) (hpotential : operator.c = fun _ => 0)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight function : SpatialPoint → ℝ)
    (hcoefficientMeasurable : Measurable coefficient) (hweightMeasurable : Measurable weight)
    (hsmooth : ContDiffOn ℝ 1 function
      (Metric.closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hnormal : ∀ point ∈ Metric.closedBall base radius, point normal = 0 →
      fderivWithin ℝ function
        (Metric.closedBall base radius ∩ {other | 0 ≤ other normal}) point
          (EuclideanSpace.single normal 1) = 0)
    (ellipticity coefficientBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hweightBound : 0 ≤ weightBound)
    (hcoefficient : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal →
      ‖coefficient point‖ ≤ coefficientBound)
    (hweight : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal → |weight point| ≤ weightBound)
    (hcoercive : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal →
      ellipticity * ‖(WithLp.toLp 2 (fun index => partialD index function point) : SpatialPoint)‖ ^ 2 ≤
        ⟪coefficient point (WithLp.toLp 2 (fun index => partialD index function point)),
          WithLp.toLp 2 (fun index => partialD index function point)⟫)
    (hvalueL2 : MemLp (evenExtension normal function) 2 (volume.restrict (Metric.ball base radius)))
    (hgradientL2 : ∀ index, MemLp
      (gradientExtension normal (fun coordinate => partialD coordinate function) index) 2
        (volume.restrict (Metric.ball base radius)))
    (hflux : ∀ column, IntegrableOn
      (fun point => ∑ row, matrix point row column * partialD row function point)
        (Metric.ball base radius ∩ upperHalfSpace normal) volume)
    (hsource : IntegrableOn
      (fun point => weight point * Real.sqrt
        (⟪coefficient point (WithLp.toLp 2 (fun index => partialD index function point)),
          WithLp.toLp 2 (fun index => partialD index function point)⟫))
      (Metric.ball base radius ∩ upperHalfSpace normal) volume)
    (hresidual : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ Metric.ball base radius →
      (∫ point in upperHalfSpace normal,
        (∑ column, (∑ row, matrix point row column * partialD row function point) *
          partialD column test point) - weight point * Real.sqrt
            (⟪coefficient point (WithLp.toLp 2 (fun index => partialD index function point)),
              WithLp.toLp 2 (fun index => partialD index function point)⟫) * test point) = 0)
    (hmaximum : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal → function point ≤ function base) :
    ∀ point ∈ Metric.ball base radius, evenExtension normal function point = function base := by
  let gradient : SpatialPoint → SpatialPoint :=
    fun point => WithLp.toLp 2 (fun index => partialD index function point)
  let extendedGradient := reflectedGradientVector normal gradient
  let extendedCoefficient := reflectedMetricOperator normal coefficient
  let extendedWeight := evenExtension normal weight
  have hgradientMeasurable : Measurable gradient := by
    apply (WithLp.measurable_toLp 2 (SpatialIndex → ℝ)).comp
    apply Measurable.of_eval
    intro index
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single index (1 : ℝ))).continuous.measurable).comp
      (measurable_fderiv ℝ function)
  have hextendedGradient := reflectedGradientVector_measurable normal hgradientMeasurable
  have hextendedCoefficient := reflectedMetricOperator_measurable normal hcoefficientMeasurable
  have hextendedWeight := signedExtension_measurable normal 1 hweightMeasurable
  have hgradientEqual (index : SpatialIndex) :
      (fun point => extendedGradient point index) =
        gradientExtension normal (fun coordinate => partialD coordinate function) index := by
    funext point
    exact reflectedGradientVector_apply normal index gradient point
  have hgradientFamily : (fun index point => extendedGradient point index) =
      gradientExtension normal (fun coordinate => partialD coordinate function) := by
    funext index
    exact hgradientEqual index
  have hextendedL2 (index : SpatialIndex) :
      MemLp (fun point => extendedGradient point index) 2 (volume.restrict (Metric.ball base radius)) := by
    rw [hgradientEqual]
    exact hgradientL2 index
  have hweakGradient : HasWeakGradOn (Metric.ball base radius) (evenExtension normal function)
      (fun index point => extendedGradient point index) := by
    rw [hgradientFamily]
    exact hasWeakGradOn_evenExtension_halfBall normal radius base hbase hsmooth
  have hreflected := localWeakSol_reflected_of_residual normal radius base hbase matrix
    (fun index => partialD index function) function
    (fun point => weight point * Real.sqrt (⟪coefficient point (gradient point), gradient point⟫))
    operator hprincipal htransport hpotential hgradientL2 hflux hsource hresidual
  have hreflectedSource :
      evenExtension normal (fun point => weight point * Real.sqrt
        (⟪coefficient point (gradient point), gradient point⟫)) =
      (fun point => extendedWeight point * Real.sqrt
        (⟪extendedCoefficient point (extendedGradient point), extendedGradient point⟫)) := by
    funext point
    exact reflected_metric_source normal coefficient weight gradient point
  have hweakEquation : LocalWeakSol (Metric.ball base radius) operator.a operator.b operator.c
      (fun point => extendedWeight point * Real.sqrt
        (⟪extendedCoefficient point (extendedGradient point), extendedGradient point⟫))
      (evenExtension normal function) (fun index point => extendedGradient point index) := by
    rw [hgradientFamily]
    rw [hreflectedSource] at hreflected
    exact hreflected
  have hgeometry : ∀ᵐ point ∂volume.restrict (Metric.ball base radius),
      ellipticity * ‖extendedGradient point‖ ^ 2 ≤
        ⟪extendedCoefficient point (extendedGradient point), extendedGradient point⟫ ∧
      ‖extendedCoefficient point‖ ≤ coefficientBound ∧ |extendedWeight point| ≤ weightBound :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun point hpoint =>
      reflected_metric_bounds normal base hbase radius coefficient weight gradient
        ellipticity coefficientBound weightBound hcoefficient hweight hcoercive point hpoint
  have hhomogeneous := isLocalWeakSolution_withMetricSourceDrift operator htransport hpotential
    extendedCoefficient extendedWeight extendedGradient hextendedCoefficient hextendedWeight
    hextendedGradient ellipticity coefficientBound weightBound hellipticity hcoefficientBound
    hweightBound hgeometry (evenExtension normal function) hvalueL2 hextendedL2 hweakGradient hweakEquation
  let driftOperator := withMetricSourceDrift operator extendedCoefficient extendedWeight extendedGradient
    hextendedCoefficient hextendedWeight hextendedGradient ellipticity coefficientBound weightBound
      hellipticity hcoefficientBound hweightBound
  have hregular := (contDiffOn_evenExtension_of_neumann normal base hbase hradius function hsmooth hnormal).1
  have hrepresentative :
      ((WithLp.toLp 2 (Fin.cons (hvalueL2.toLp (evenExtension normal function))
        (fun index => (hextendedL2 index).toLp (fun point => extendedGradient point index))) :
          H1amb (Metric.ball base radius)) 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (Metric.ball base radius)] evenExtension normal function :=
    hvalueL2.coeFn_toLp
  have hbound (point : SpatialPoint) (hpoint : point ∈ Metric.ball base radius) :
      evenExtension normal function point ≤ evenExtension normal function base := by
    have hbaseValue : evenExtension normal function base = function base := by
      exact signedExtension_of_nonneg normal 1 function (by simp [hbase])
    rw [hbaseValue]
    by_cases hupper : 0 ≤ point normal
    · rw [show evenExtension normal function point = function point from
        signedExtension_of_nonneg normal 1 function hupper]
      exact hmaximum point hpoint hupper
    · have hreflection : reflection normal point ∈ Metric.ball base radius := by
        simpa only [Metric.mem_ball, reflection_dist_center normal base hbase] using hpoint
      have hnormal' : 0 ≤ (reflection normal point) normal := by
        rw [reflection_apply_normal]
        linarith
      rw [show evenExtension normal function point = function (reflection normal point) by
        simp only [evenExtension, signedExtension_of_neg normal 1 function (lt_of_not_ge hupper), one_mul]]
      exact hmaximum _ hreflection hnormal'
  have hsourceNonpos : ∀ᵐ point ∂volume.restrict (Metric.ball base radius),
      ((0 : L2D (Metric.ball base radius)) point : ℝ) ≤ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Metric.ball base radius))] with point hpoint
    simpa only [Pi.zero_apply] using le_of_eq hpoint
  have hconstant := weak_strong_maximum Metric.isOpen_ball
    (convex_ball base radius).isPreconnected driftOperator hoperator rfl hregular
    hhomogeneous hsourceNonpos hrepresentative (Metric.mem_ball_self hradius) hbound
  intro point hpoint
  exact (hconstant point hpoint).trans
    (signedExtension_of_nonneg normal 1 function (by simp [hbase]))

end JSPPenrose.WeakComparison
