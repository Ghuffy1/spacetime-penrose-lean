module

public import JSPPenrose.IntrinsicPositivePart
public import JSPPenrose.IntrinsicSmallSetEstimate
public import JSPPenrose.IntrinsicGlobalLevelSet
public import JSPPenrose.IntrinsicValueSupport
public import JSPPenrose.ScalarTruncationSourceBound

/-!
The intrinsic weak maximum principle for a scalar source bounded by the
gradient magnitude. Compactness supplies the small-set estimate and
actual completed positive parts supply the test functions. The drift
bound can be any finite nonnegative constant.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicMaximumMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicMaximumBorelSpace : BorelSpace M := ⟨rfl⟩

theorem weak_maximum_of_compact_value
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (endChart : AsymptoticEnd M)
    (poincare : ℝ) (hpoincare : 0 ≤ poincare)
    (hpoincareBound : ∀ value : IntrinsicH1 data domain hcompact,
      ‖valueMap data hcompact value‖ ^ 2 ≤ poincare * ‖gradientMagnitude data hcompact value‖ ^ 2)
    (hcompactValue : IsCompactOperator (valueMap data hcompact))
    (function : IntrinsicH1 data domain hcompact) (source : Lp ℝ 2 data.volume)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hsource : ∀ᵐ point ∂data.volume,
      |source point| ≤ bound * gradientMagnitude data hcompact function point)
    (hsubsolution : ∀ test : IntrinsicH1 data domain hcompact,
      (∀ᵐ point ∂data.volume, 0 ≤ valueMap data hcompact test point) →
        dirichletForm data hcompact function test ≤ inner ℝ source (valueMap data hcompact test)) :
    ∀ᵐ point ∂data.volume, valueMap data hcompact function point ≤ 0 := by
  classical
  let compact := closure domain
  let measure := data.volume.restrict compact
  let values := valueMap data hcompact function
  let gradients := gradientMagnitude data hcompact function
  let epsilon := 1 / (2 * (bound + 1))
  have hepsilon : 0 < epsilon := div_pos one_pos (by positivity)
  have hcoefficient : bound * epsilon < 1 := by
    dsimp only [epsilon]
    rw [mul_one_div, div_lt_one (by positivity : 0 < 2 * (bound + 1))]
    linarith
  obtain ⟨delta, hdelta, hsmall⟩ := exists_small_set_gradient_bound_of_poincare
    data hcompact poincare hpoincare hpoincareBound hcompactValue hepsilon
  letI : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  letI : IsFiniteMeasure measure := ⟨by
    change (data.volume.restrict compact) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hcompact.measure_lt_top⟩
  have hgradientSupport := gradientMagnitude_zero_off_closure data hcompact function
  have hactiveMeasure (level : ℝ) :
      data.volume (EllipticPdes.truncSupport values gradients level) =
        measure (EllipticPdes.truncSupport values gradients level) := by
    change data.volume (EllipticPdes.truncSupport values gradients level) =
      data.volume.restrict compact (EllipticPdes.truncSupport values gradients level)
    rw [Measure.restrict_apply' hcompact.measurableSet]
    apply measure_congr
    filter_upwards [hgradientSupport] with point hpoint
    change (point ∈ EllipticPdes.truncSupport values gradients level) ↔
      point ∈ EllipticPdes.truncSupport values gradients level ∩ compact
    constructor
    · intro hactive
      refine ⟨hactive, ?_⟩
      by_contra houtside
      exact hactive.2 (hpoint houtside)
    · exact fun hmember => hmember.1
  have hlevel (level : ℝ) (hlevel : 0 ≤ level)
      (hpositive : 0 < measure {point | level < values point}) :
      delta ≤ (measure (EllipticPdes.truncSupport values gradients level)).toReal := by
    let test := positivePart data hcompact level hlevel function
    have htestValue : (valueMap data hcompact test : M → ℝ) =ᵐ[data.volume]
        fun point => max (values point - level) 0 := positivePart_value_ae data hcompact level hlevel function
    have htestGradient : (gradientMagnitude data hcompact test : M → ℝ) =ᵐ[data.volume]
        fun point => if level < values point then gradients point else 0 :=
      positivePart_gradient_ae data hcompact level hlevel function
    have hnonnegative : ∀ᵐ point ∂data.volume, 0 ≤ valueMap data hcompact test point :=
      htestValue.mono fun point hpoint => hpoint ▸ le_max_right _ _
    have henergy : ‖gradientMagnitude data hcompact test‖ ^ 2 ≤
        bound * ‖gradientMagnitude data hcompact test‖ *
          (eLpNorm (valueMap data hcompact test : M → ℝ) 2
            (data.volume.restrict (EllipticPdes.truncSupport values gradients level))).toReal := by
      calc
        _ = dirichletForm data hcompact test test := gradientMagnitude_norm_sq data hcompact test
        _ = dirichletForm data hcompact function test :=
          (dirichletForm_positivePart data hcompact level hlevel function).symm
        _ ≤ inner ℝ source (valueMap data hcompact test) := hsubsolution test hnonnegative
        _ ≤ _ := ScalarTruncationSourceBound.inner_source_truncation_le
          values gradients source (valueMap data hcompact test) (gradientMagnitude data hcompact test)
          level bound hbound hsource htestValue htestGradient
    have hgradientPositive : 0 < ‖gradientMagnitude data hcompact test‖ := by
      by_contra hnot
      have hgradientZero : ‖gradientMagnitude data hcompact test‖ = 0 :=
        le_antisymm (not_lt.mp hnot) (norm_nonneg _)
      have hvalueZero : valueMap data hcompact test = 0 := by
        apply norm_eq_zero.mp
        have hp := hpoincareBound test
        rw [hgradientZero] at hp
        nlinarith [norm_nonneg (valueMap data hcompact test)]
      have hnormZero : eLpNorm (valueMap data hcompact test : M → ℝ) 2 measure = 0 := by
        rw [hvalueZero]
        rw [eLpNorm_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 data.volume)), eLpNorm_zero]
      have hmeasureZero := EllipticPdes.measure_superlevel_eq_zero_of_eLpNorm_eq_zero
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (ae_restrict_of_ae htestValue) hnormZero
      exact hpositive.ne' hmeasureZero
    by_contra hnot
    have hmeasureSmall : measure (EllipticPdes.truncSupport values gradients level) ≤
        ENNReal.ofReal delta :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hdelta.le).mpr (not_le.mp hnot).le
    have hglobalSmall : data.volume (EllipticPdes.truncSupport values gradients level) ≤
        ENNReal.ofReal delta := by
      rw [hactiveMeasure]
      exact hmeasureSmall
    have hrestriction := hsmall test (EllipticPdes.truncSupport values gradients level) hglobalSmall
    have hscaled := mul_le_mul_of_nonneg_left hrestriction
      (mul_nonneg hbound (norm_nonneg (gradientMagnitude data hcompact test)))
    have hquadratic : ‖gradientMagnitude data hcompact test‖ ^ 2 ≤
        (bound * epsilon) * ‖gradientMagnitude data hcompact test‖ ^ 2 := by
      have h := henergy.trans hscaled
      nlinarith only [h]
    have hstrict := mul_lt_mul_of_pos_right hcoefficient (sq_pos_of_pos hgradientPositive)
    exact (not_lt_of_ge hquadratic) (by simpa only [one_mul] using hstrict)
  have hnull : measure {point | 0 < values point} = 0 :=
    EllipticPdes.measure_superlevel_eq_zero (Lp.stronglyMeasurable values).measurable
      (Lp.stronglyMeasurable gradients).measurable
      (fun level => ae_restrict_of_ae (gradientMagnitude_zero_on_level data hcompact endChart function level))
      hdelta hlevel
  have hnonpos : ∀ᵐ point ∂measure, values point ≤ 0 := by
    rw [ae_iff]
    simpa only [not_le] using hnull
  have hinside : ∀ᵐ point ∂data.volume, point ∈ compact → values point ≤ 0 :=
    (ae_restrict_iff' hcompact.measurableSet).mp hnonpos
  filter_upwards [hinside, valueMap_zero_off_closure data hcompact function] with point hpoint houtside
  by_cases hmember : point ∈ compact
  · exact hpoint hmember
  · rw [houtside hmember]

theorem weak_maximum_on_actual_truncation [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (function : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact)
    (source : Lp ℝ 2 data.volume) (bound : ℝ) (hbound : 0 ≤ bound)
    (hsource : ∀ᵐ point ∂data.volume,
      |source point| ≤ bound * gradientMagnitude data hcompact function point)
    (hsubsolution : ∀ test : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
      (∀ᵐ point ∂data.volume, 0 ≤ valueMap data hcompact test point) →
        dirichletForm data hcompact function test ≤ inner ℝ source (valueMap data hcompact test)) :
    ∀ᵐ point ∂data.volume, valueMap data hcompact function point ≤ 0 := by
  have hcompactValue := isCompactOperator_valueMap endChart data hcompact
  obtain ⟨poincare, hpoincare, hestimate⟩ := exists_poincare_of_compact_value_on_actual_truncation
    data endChart hdecay hcore radius hradius hcompact hcompactValue
  apply weak_maximum_of_compact_value data hcompact endChart poincare hpoincare.le
    (fun value => ?_) hcompactValue function source bound hbound hsource hsubsolution
  rw [gradientMagnitude_norm_sq]
  exact hestimate value

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
