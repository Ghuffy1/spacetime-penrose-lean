module

public import JSPPenrose.EvenExtensionH1
public import JSPPenrose.BoundarySourceH1Bridge
public import JSPPenrose.CompactCoordinateCover

/-!
One-sided C1 regularity gives actual L2 representatives for a scalar and
its derivatives on an upper half-ball. Their even and signed reflections
have the genuine weak-gradient identity across the interface. Upper-side
integral estimates transfer with the exact factor two.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem gradientExtension_normal (normal : SpatialIndex)
    (gradient : SpatialIndex → SpatialPoint → ℝ) :
    gradientExtension normal gradient normal = signedExtension normal (-1) (gradient normal) := by
  simp only [gradientExtension, reflectionSign, ite_true]

theorem gradientExtension_tangential (normal index : SpatialIndex) (hindex : index ≠ normal)
    (gradient : SpatialIndex → SpatialPoint → ℝ) :
    gradientExtension normal gradient index = evenExtension normal (gradient index) := by
  simp only [gradientExtension, reflectionSign, ite_eq_right hindex, evenExtension]

theorem memLp_partialD_on_upperHalfBall_of_contDiffOn
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (hunique : UniqueDiffOn ℝ
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    {function : SpatialPoint → ℝ}
    (hfunction : ContDiffOn ℝ 1 function
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal})) :
    MemLp function 2 (volume.restrict (Metric.ball base radius ∩ upperHalfSpace normal)) ∧
      ∀ index : SpatialIndex, MemLp (partialD index function) 2
        (volume.restrict (Metric.ball base radius ∩ upperHalfSpace normal)) := by
  let closedUpperBall := Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}
  let openUpperBall := Metric.ball base radius ∩ upperHalfSpace normal
  have hclosedHalf : IsClosed {point : SpatialPoint | 0 ≤ point normal} :=
    isClosed_le continuous_const (EuclideanSpace.proj normal).continuous
  have hcompact : IsCompact closedUpperBall :=
    (isCompact_closedBall base radius).inter_right hclosedHalf
  have hmeasurable : MeasurableSet openUpperBall :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hsubset : openUpperBall ⊆ closedUpperBall := by
    intro point hpoint
    refine ⟨Metric.ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point normal
    have hpositive : 0 < point normal := hpoint.2
    exact hpositive.le
  refine ⟨memLp_two_of_continuousOn_compact hmeasurable hcompact hsubset hfunction.continuousOn, ?_⟩
  intro index
  have hwithinContinuous : ContinuousOn
      (fun point => fderivWithin ℝ function closedUpperBall point (spatialDirection index)) closedUpperBall :=
    (hfunction.continuousOn_fderivWithin hunique le_rfl).clm_apply continuousOn_const
  have hwithin : MemLp
      (fun point => fderivWithin ℝ function closedUpperBall point (spatialDirection index))
      2 (volume.restrict openUpperBall) :=
    memLp_two_of_continuousOn_compact hmeasurable hcompact hsubset hwithinContinuous
  apply hwithin.ae_eq
  filter_upwards [ae_restrict_mem hmeasurable] with point hpoint
  have hopen : IsOpen openUpperBall :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous)
  have hneighborhood : closedUpperBall ∈ 𝓝 point :=
    Filter.mem_of_superset (hopen.mem_nhds hpoint) hsubset
  rw [fderivWithin_of_mem_nhds hneighborhood]
  rfl

theorem evenExtension_H1_bounds_of_contDiffOn
    (normal : SpatialIndex) (radius : ℝ) (base : SpatialPoint) (hbase : base normal = 0)
    (hunique : UniqueDiffOn ℝ
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    {function : SpatialPoint → ℝ}
    (hfunction : ContDiffOn ℝ 1 function
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (valueBound : ℝ) (derivativeBound : SpatialIndex → ℝ)
    (hvalueBound : (∫ point in Metric.ball base radius ∩ upperHalfSpace normal,
      function point ^ 2) ≤ valueBound)
    (hderivativeBound : ∀ index, (∫ point in Metric.ball base radius ∩ upperHalfSpace normal,
      (partialD index function point) ^ 2) ≤ derivativeBound index) :
    HasWeakGradOn (Metric.ball base radius) (evenExtension normal function)
      (gradientExtension normal (fun index => partialD index function)) ∧
    ∃ hextension : MemLp (evenExtension normal function) 2
        (volume.restrict (Metric.ball base radius)),
      ‖hextension.toLp (evenExtension normal function)‖ ^ 2 ≤ 2 * valueBound ∧
      ∀ index, ∃ hderivative : MemLp
          (gradientExtension normal (fun coordinate => partialD coordinate function) index) 2
          (volume.restrict (Metric.ball base radius)),
        ‖hderivative.toLp
          (gradientExtension normal (fun coordinate => partialD coordinate function) index)‖ ^ 2 ≤
          2 * derivativeBound index := by
  obtain ⟨hvalue, hgradient⟩ :=
    memLp_partialD_on_upperHalfBall_of_contDiffOn normal base radius hunique hfunction
  obtain ⟨hweak, hextension, hnorm, hderivative⟩ :=
    evenExtension_H1_on_ball normal radius base hbase hfunction hvalue hgradient
  refine ⟨hweak, hextension, ?_, ?_⟩
  · rw [hnorm, lp_norm_sq_eq_integral_sq]
    exact mul_le_mul_of_nonneg_left hvalueBound (by norm_num)
  · intro index
    obtain ⟨hpartial, hpartialNorm⟩ := hderivative index
    refine ⟨hpartial, ?_⟩
    rw [hpartialNorm, lp_norm_sq_eq_integral_sq]
    exact mul_le_mul_of_nonneg_left (hderivativeBound index) (by norm_num)

end JSPPenrose.NeumannReflection

namespace JSPPenrose.RegularizedNorm

open EllipticPdes.Sobolev EllipticPdes.Embedding NeumannReflection

theorem integral_le_weighted_bounds
    {X : Type*} [MeasurableSpace X] {measure : Measure X} [IsFiniteMeasure measure]
    {left first second : X → ℝ} (hleft : Integrable left measure)
    (hfirst : Integrable first measure) (hsecond : Integrable second measure)
    (firstCoefficient secondCoefficient constant firstBound secondBound : ℝ)
    (hfirstCoefficient : 0 ≤ firstCoefficient) (hsecondCoefficient : 0 ≤ secondCoefficient)
    (hpointwise : ∀ᵐ point ∂measure, left point ≤
      firstCoefficient * first point + secondCoefficient * second point + constant)
    (hfirstBound : (∫ point, first point ∂measure) ≤ firstBound)
    (hsecondBound : (∫ point, second point ∂measure) ≤ secondBound) :
    (∫ point, left point ∂measure) ≤
      firstCoefficient * firstBound + secondCoefficient * secondBound +
        constant * (∫ _point : X, (1 : ℝ) ∂measure) := by
  have hsum : Integrable (fun point => firstCoefficient * first point +
      secondCoefficient * second point + constant) measure :=
    ((hfirst.const_mul firstCoefficient).add (hsecond.const_mul secondCoefficient)).add
      (integrable_const constant)
  have h := integral_mono_ae hleft hsum hpointwise
  have hsplit := integral_add (μ := measure)
    (f := fun point => firstCoefficient * first point + secondCoefficient * second point)
    (g := fun _point => constant)
    ((hfirst.const_mul firstCoefficient).add (hsecond.const_mul secondCoefficient))
    (integrable_const constant)
  rw [hsplit, integral_add (μ := measure)
    (f := fun point => firstCoefficient * first point)
    (g := fun point => secondCoefficient * second point)
    (hfirst.const_mul firstCoefficient) (hsecond.const_mul secondCoefficient)] at h
  simp only [integral_const_mul] at h
  have hconstantIntegral : (∫ _point : X, constant ∂measure) =
      constant * (∫ _point : X, (1 : ℝ) ∂measure) := by
    simpa only [mul_one] using
      (integral_const_mul (μ := measure) constant (fun _point : X => (1 : ℝ)))
  rw [hconstantIntegral] at h
  exact h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hfirstBound hfirstCoefficient)
    (mul_le_mul_of_nonneg_left hsecondBound hsecondCoefficient)) le_rfl)

theorem weightedCoordinateSourceWithin_evenExtension_H1
    (base : SpatialPoint) (radius : ℝ) (hbase : base 0 = 0) (hradius : 0 < radius)
    {coefficient : TensorField} {weight regularizer forcing function : SpatialPoint → ℝ}
    (hcoefficient : ContDiffOn ℝ 1 coefficient
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hweight : ContDiffOn ℝ 1 weight
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hregularizer : ContDiffOn ℝ 1 regularizer
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hforcing : ContDiffOn ℝ 1 forcing
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hfunction : ContDiffOn ℝ 2 function
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hpositive : ∀ point ∈ Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0},
      ∀ vector : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (scale : ℝ)
    (hnonzero : ∀ point ∈ Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0},
      scale * regularizer point ≠ 0)
    (valueBound : ℝ) (derivativeBound : SpatialIndex → ℝ)
    (hvalueBound : (∫ point in Metric.ball base radius ∩ upperHalfSpace 0,
      (weightedCoordinateSourceWithin
        (Metric.closedBall base radius ∩ {other : SpatialPoint | 0 ≤ other 0})
        coefficient weight regularizer forcing function scale point) ^ 2) ≤ valueBound)
    (hderivativeBound : ∀ index, (∫ point in Metric.ball base radius ∩ upperHalfSpace 0,
      (partialD index (weightedCoordinateSourceWithin
        (Metric.closedBall base radius ∩ {other : SpatialPoint | 0 ≤ other 0})
        coefficient weight regularizer forcing function scale) point) ^ 2) ≤ derivativeBound index) :
    let source := weightedCoordinateSourceWithin
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0})
      coefficient weight regularizer forcing function scale
    HasWeakGradOn (Metric.ball base radius) (evenExtension 0 source)
      (gradientExtension 0 (fun index => partialD index source)) ∧
    ∃ hsource : MemLp (evenExtension 0 source) 2 (volume.restrict (Metric.ball base radius)),
      ‖hsource.toLp (evenExtension 0 source)‖ ^ 2 ≤ 2 * valueBound ∧
      ∀ index, ∃ hderivative : MemLp
          (gradientExtension 0 (fun coordinate => partialD coordinate source) index) 2
          (volume.restrict (Metric.ball base radius)),
        ‖hderivative.toLp
          (gradientExtension 0 (fun coordinate => partialD coordinate source) index)‖ ^ 2 ≤
          2 * derivativeBound index := by
  let domain := Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}
  have hunique : UniqueDiffOn ℝ domain := by
    have hbaseRange : base ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hbase.ge
    simpa only [domain, range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  have hsourceRegularity := weightedCoordinateSourceWithin_contDiffOn hunique
    hcoefficient hweight hregularizer hforcing hfunction hpositive scale hnonzero
  exact evenExtension_H1_bounds_of_contDiffOn 0 radius base hbase hunique hsourceRegularity
    valueBound derivativeBound hvalueBound hderivativeBound

theorem weightedCoordinateSourceWithin_evenExtension_H1_of_H2_bounds
    (base : SpatialPoint) (radius ellipticity bound : ℝ)
    (hbase : base 0 = 0) (hradius : 0 < radius)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (hcoefficient : ContDiffOn ℝ 1 coefficient
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hweight : ContDiffOn ℝ 1 weight
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hregularizer : ContDiffOn ℝ 1 regularizer
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hforcing : ContDiffOn ℝ 1 forcing
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hcoercive : ∀ point ∈ Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0},
      ∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hoperatorBound : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace 0,
      ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hcoefficientBound : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace 0,
      ‖fderiv ℝ coefficient point‖ ≤ bound)
    (hweightBound : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace 0, |weight point| ≤ bound)
    (hweightDerivativeBound : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace 0,
      ‖fderiv ℝ weight point‖ ≤ bound)
    (hregularizerBound : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace 0,
      |regularizer point| ≤ bound)
    (hregularizerDerivativeBound : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace 0,
      ‖fderiv ℝ regularizer point‖ ≤ bound)
    (hforcingBound : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace 0, |forcing point| ≤ bound)
    (hforcingDerivativeBound : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace 0,
      ‖fderiv ℝ forcing point‖ ≤ bound)
    (function : SpatialPoint → ℝ) (scale gradientBound hessianBound : ℝ)
    (hscale : |scale| ≤ 1)
    (hfunction : ContDiffOn ℝ 2 function
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hnonzero : ∀ point ∈ Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0},
      scale * regularizer point ≠ 0)
    (hgradientIntegrable : IntegrableOn (fun point => ‖gradient function point‖ ^ 2)
      (Metric.ball base radius ∩ upperHalfSpace 0) volume)
    (hhessianIntegrable : IntegrableOn (fun point => ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      (partialD first (partialD second function) point) ^ 2)
      (Metric.ball base radius ∩ upperHalfSpace 0) volume)
    (hgradientBound : (∫ point in Metric.ball base radius ∩ upperHalfSpace 0,
      ‖gradient function point‖ ^ 2) ≤ gradientBound)
    (hhessianBound : (∫ point in Metric.ball base radius ∩ upperHalfSpace 0,
      ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (partialD first (partialD second function) point) ^ 2) ≤ hessianBound) :
    let source := weightedCoordinateSourceWithin
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0})
      coefficient weight regularizer forcing function scale
    let mass := ∫ _point : SpatialPoint in Metric.ball base radius ∩ upperHalfSpace 0, (1 : ℝ)
    HasWeakGradOn (Metric.ball base radius) (evenExtension 0 source)
      (gradientExtension 0 (fun index => partialD index source)) ∧
    ∃ hsource : MemLp (evenExtension 0 source) 2 (volume.restrict (Metric.ball base radius)),
      ‖hsource.toLp (evenExtension 0 source)‖ ^ 2 ≤
        4 * (bound * Real.sqrt bound) ^ 2 * gradientBound +
          4 * (bound ^ 2 + bound) ^ 2 * mass ∧
      ∀ index, ∃ hderivative : MemLp
          (gradientExtension 0 (fun coordinate => partialD coordinate source) index) 2
          (volume.restrict (Metric.ball base radius)),
        ‖hderivative.toLp
          (gradientExtension 0 (fun coordinate => partialD coordinate source) index)‖ ^ 2 ≤
          72 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2 * hessianBound +
            8 * (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
              bound * Real.sqrt bound) ^ 2 * gradientBound +
            8 * (2 * bound ^ 2 + bound) ^ 2 * mass := by
  let domain := Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}
  let upper := Metric.ball base radius ∩ upperHalfSpace 0
  let source := weightedCoordinateSourceWithin domain coefficient weight regularizer forcing function scale
  let hessian := fun point => ∑ first : SpatialIndex, ∑ second : SpatialIndex,
    (partialD first (partialD second function) point) ^ 2
  let mass := ∫ _point : SpatialPoint in upper, (1 : ℝ)
  have hupper : IsOpen upper := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hsubset : upper ⊆ domain := by
    intro point hpoint
    refine ⟨Metric.ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    have hpositive : 0 < point 0 := hpoint.2
    exact hpositive.le
  have hneighborhood (point : SpatialPoint) (hpoint : point ∈ upper) : domain ∈ 𝓝 point :=
    Filter.mem_of_superset (hupper.mem_nhds hpoint) hsubset
  have hunique : UniqueDiffOn ℝ domain := by
    have hbaseRange : base ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hbase.ge
    simpa only [domain, range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  have hpositive : ∀ point ∈ domain, ∀ vector : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫ :=
    fun point hpoint vector =>
      (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive point hpoint vector)
  have hsourceRegularity : ContDiffOn ℝ 1 source domain :=
    weightedCoordinateSourceWithin_contDiffOn hunique hcoefficient hweight hregularizer hforcing
      hfunction hpositive scale hnonzero
  obtain ⟨hsourceL2, hsourceDerivativeL2⟩ :=
    memLp_partialD_on_upperHalfBall_of_contDiffOn 0 base radius hunique hsourceRegularity
  let : IsFiniteMeasure (volume.restrict upper) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (hsubset.trans Set.inter_subset_left)).trans_lt
      (isCompact_closedBall base radius).measure_lt_top⟩
  have hsourceGrowth (point : SpatialPoint) (hpoint : point ∈ upper) :
      |source point| ≤ (bound * Real.sqrt bound) * ‖gradient function point‖ + (bound ^ 2 + bound) := by
    have hgradient : gradientWithin function domain point = gradient function point := by
      unfold gradientWithin gradient
      rw [fderivWithin_of_mem_nhds (hneighborhood point hpoint)]
    have hnorm := metricValue_le_sqrt_bound_mul_norm_add_abs
      (Elliptic.matrixCLM (coefficient point)) (gradient function point)
      (scale * regularizer point) bound hbound (hoperatorBound point hpoint)
      (hpositive point (hsubset hpoint) _)
    have hregularizerValue : |scale * regularizer point| ≤ bound := by
      rw [abs_mul]
      exact (mul_le_mul hscale (hregularizerBound point hpoint) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul bound)
    have hforcingValue : |scale * forcing point| ≤ bound := by
      rw [abs_mul]
      exact (mul_le_mul hscale (hforcingBound point hpoint) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul bound)
    have hnormBound : metricValue (Elliptic.matrixCLM (coefficient point))
        (gradient function point) (scale * regularizer point) ≤
          Real.sqrt bound * ‖gradient function point‖ + bound :=
      hnorm.trans (add_le_add le_rfl hregularizerValue)
    have hnormNonnegative : 0 ≤ metricValue (Elliptic.matrixCLM (coefficient point))
        (gradient function point) (scale * regularizer point) := Real.sqrt_nonneg _
    change |weight point * metricValue (Elliptic.matrixCLM (coefficient point))
      (gradientWithin function domain point) (scale * regularizer point) + scale * forcing point| ≤ _
    rw [hgradient]
    calc
      _ ≤ |weight point| * metricValue (Elliptic.matrixCLM (coefficient point))
          (gradient function point) (scale * regularizer point) + |scale * forcing point| := by
        simpa only [abs_mul, abs_of_nonneg hnormNonnegative] using
          (abs_add_le (weight point * metricValue (Elliptic.matrixCLM (coefficient point))
            (gradient function point) (scale * regularizer point)) (scale * forcing point))
      _ ≤ bound * (Real.sqrt bound * ‖gradient function point‖ + bound) + bound :=
        add_le_add (mul_le_mul (hweightBound point hpoint) hnormBound hnormNonnegative hbound)
          hforcingValue
      _ = _ := by ring
  have hsourceSquare (point : SpatialPoint) (hpoint : point ∈ upper) :
      source point ^ 2 ≤ 2 * (bound * Real.sqrt bound) ^ 2 * ‖gradient function point‖ ^ 2 +
        2 * (bound ^ 2 + bound) ^ 2 :=
    source_square_le_of_linear_growth (source point) ‖gradient function point‖
      (bound * Real.sqrt bound) (bound ^ 2 + bound) (norm_nonneg _) (by positivity) (by positivity)
      (hsourceGrowth point hpoint)
  have hsourceUpperBound : (∫ point in upper, source point ^ 2) ≤
      2 * (bound * Real.sqrt bound) ^ 2 * gradientBound + 2 * (bound ^ 2 + bound) ^ 2 * mass := by
    have hzero : Integrable (fun _point : SpatialPoint => (0 : ℝ)) (volume.restrict upper) :=
      integrable_const (μ := volume.restrict upper) (0 : ℝ)
    have h := integral_le_weighted_bounds hsourceL2.integrable_sq hgradientIntegrable
      hzero
      (2 * (bound * Real.sqrt bound) ^ 2) 0 (2 * (bound ^ 2 + bound) ^ 2) gradientBound 0
      (by positivity) le_rfl
      (ae_restrict_of_forall_mem hupper.measurableSet fun point hpoint => by
        simpa only [zero_mul, add_zero] using hsourceSquare point hpoint)
      hgradientBound (by simp)
    simpa only [zero_mul, add_zero] using h
  have hsourcePartialSquare (point : SpatialPoint) (hpoint : point ∈ upper) (index : SpatialIndex) :
      (partialD index source point) ^ 2 ≤
        36 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2 * hessian point +
          4 * (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
            bound * Real.sqrt bound) ^ 2 * ‖gradient function point‖ ^ 2 +
          4 * (2 * bound ^ 2 + bound) ^ 2 :=
    weightedCoordinateSourceWithin_partial_square_bound (hneighborhood point hpoint)
      hcoefficient hweight hregularizer hforcing hfunction ellipticity bound scale hellipticity hbound hscale
      (hnonzero point (hsubset hpoint)) (hcoercive point (hsubset hpoint))
      (hoperatorBound point hpoint) (hcoefficientBound point hpoint) (hweightBound point hpoint)
      (hweightDerivativeBound point hpoint) (hregularizerBound point hpoint)
      (hregularizerDerivativeBound point hpoint) (hforcingDerivativeBound point hpoint) index
  have hsourcePartialUpperBound (index : SpatialIndex) :
      (∫ point in upper, (partialD index source point) ^ 2) ≤
        36 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2 * hessianBound +
          4 * (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
            bound * Real.sqrt bound) ^ 2 * gradientBound +
          4 * (2 * bound ^ 2 + bound) ^ 2 * mass :=
    integral_le_weighted_bounds (hsourceDerivativeL2 index).integrable_sq hhessianIntegrable
      hgradientIntegrable (36 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2)
      (4 * (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) + bound * Real.sqrt bound) ^ 2)
      (4 * (2 * bound ^ 2 + bound) ^ 2) hessianBound gradientBound (by positivity) (by positivity)
      (ae_restrict_of_forall_mem hupper.measurableSet fun point hpoint =>
        hsourcePartialSquare point hpoint index) hhessianBound hgradientBound
  obtain ⟨hweak, hsource, hsourceBound, hderivatives⟩ :=
    evenExtension_H1_bounds_of_contDiffOn 0 radius base hbase hunique hsourceRegularity
      (2 * (bound * Real.sqrt bound) ^ 2 * gradientBound + 2 * (bound ^ 2 + bound) ^ 2 * mass)
      (fun _ => 36 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2 * hessianBound +
        4 * (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
          bound * Real.sqrt bound) ^ 2 * gradientBound + 4 * (2 * bound ^ 2 + bound) ^ 2 * mass)
      hsourceUpperBound hsourcePartialUpperBound
  refine ⟨hweak, hsource, ?_, ?_⟩
  · convert hsourceBound using 1
    ring
  · intro index
    obtain ⟨hderivative, hderivativeBound⟩ := hderivatives index
    refine ⟨hderivative, ?_⟩
    convert hderivativeBound using 1
    ring

end JSPPenrose.RegularizedNorm
