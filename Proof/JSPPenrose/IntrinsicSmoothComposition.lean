module

public import JSPPenrose.IntrinsicGeneratorComposition
public import JSPPenrose.WeightedScalarComposition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
Smooth scalar composition extends continuously to the intrinsic H1
completion. A fixed smooth anchor controls the gradient difference.
Only the multiplier of that fixed gradient passes to the limit, using
the L2 weighted-composition lemma for a bounded continuous derivative.

The completion extension uses mathlib's dense-inducing extension and
its Cauchy-filter criterion. All estimates below are derived on the
actual smooth generators before that extension is defined.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

namespace JSPPenrose

namespace WeightedScalarComposition

variable {X : Type*} [MeasurableSpace X] {measure : Measure X}

theorem weightedDifference_self
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (weight value : Lp ℝ 2 measure) :
    weightedDifference scalar hcontinuous bound hbound weight value value = 0 := by
  apply Lp.ext
  filter_upwards [weightedDifference_ae scalar hcontinuous bound hbound weight value value,
    Lp.coeFn_zero ℝ 2 measure] with point hdifference hzero
  rw [hdifference, hzero, Pi.zero_apply, sub_self, zero_mul]

theorem weightedDifference_split
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (weight first second center : Lp ℝ 2 measure) :
    weightedDifference scalar hcontinuous bound hbound weight first second =
      weightedDifference scalar hcontinuous bound hbound weight first center -
        weightedDifference scalar hcontinuous bound hbound weight second center := by
  apply Lp.ext
  filter_upwards [weightedDifference_ae scalar hcontinuous bound hbound weight first second,
    weightedDifference_ae scalar hcontinuous bound hbound weight first center,
    weightedDifference_ae scalar hcontinuous bound hbound weight second center,
    Lp.coeFn_sub
      (weightedDifference scalar hcontinuous bound hbound weight first center)
      (weightedDifference scalar hcontinuous bound hbound weight second center)]
    with point hpair hfirst hsecond hsub
  rw [hpair, hsub, Pi.sub_apply, hfirst, hsecond]
  ring

end WeightedScalarComposition

namespace ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance smoothCompositionMeasurableSpace : MeasurableSpace M := borel M
local instance smoothCompositionBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

theorem norm_le_value_gradient_sum (function : EnergyGenerator data domain hcompact) :
    ‖function‖ ≤ ‖valueLp data hcompact function‖ + ‖gradientSizeLp data hcompact function‖ := by
  have hidentity : ‖function‖ ^ 2 = ‖valueLp data hcompact function‖ ^ 2 +
      ‖gradientSizeLp data hcompact function‖ ^ 2 := by
    rw [norm_sq, valueLp_norm_sq, gradientSizeLp_norm_sq,
      SmoothInitialData.scalarH1Energy]
    change (∫ point, (toSmooth data hcompact function : M → ℝ) point ^ 2 +
      gradientSize data hcompact function point ^ 2 ∂data.volume) = _
    exact integral_add (value_memLp data hcompact function).integrable_sq
      (gradientSize_memLp data hcompact function).integrable_sq
  have hproduct := mul_nonneg (norm_nonneg (valueLp data hcompact function))
    (norm_nonneg (gradientSizeLp data hcompact function))
  nlinarith [norm_nonneg function, norm_nonneg (valueLp data hcompact function),
    norm_nonneg (gradientSizeLp data hcompact function)]

theorem smoothComposition_value_norm_sub_le
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (first second : EnergyGenerator data domain hcompact) :
    ‖valueLp data hcompact (smoothComposition data hcompact scalar hscalar hzero first -
        smoothComposition data hcompact scalar hscalar hzero second)‖ ≤
      bound * ‖first - second‖ := by
  have hvalue :
      ‖valueLp data hcompact (smoothComposition data hcompact scalar hscalar hzero first -
          smoothComposition data hcompact scalar hscalar hzero second)‖ ≤
        bound * ‖valueLp data hcompact (first - second)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [valueLp_ae data hcompact
      (smoothComposition data hcompact scalar hscalar hzero first -
        smoothComposition data hcompact scalar hscalar hzero second),
      valueLp_ae data hcompact (first - second)] with point hcomposed hraw
    rw [hcomposed, hraw, Real.norm_eq_abs, Real.norm_eq_abs]
    exact smoothComposition_value_sub_le data hcompact scalar hscalar hzero bound hbound
      first second point
  have hnonnegative : 0 ≤ bound := (abs_nonneg (deriv scalar 0)).trans (hbound 0)
  exact hvalue.trans (mul_le_mul_of_nonneg_left (valueLp_norm_le data hcompact _) hnonnegative)

theorem smoothComposition_fixed_anchor_norm_bound
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (first second anchor : EnergyGenerator data domain hcompact) :
    ‖smoothComposition data hcompact scalar hscalar hzero first -
        smoothComposition data hcompact scalar hscalar hzero second‖ ≤
      bound * ‖first - second‖ + bound * ‖first - anchor‖ + bound * ‖second - anchor‖ +
        ‖WeightedScalarComposition.weightedDifference (deriv scalar)
          (hscalar.continuous_deriv (by simp)) bound hbound
          (gradientSizeLp data hcompact anchor)
          (valueLp data hcompact first) (valueLp data hcompact second)‖ := by
  let output := smoothComposition data hcompact scalar hscalar hzero first -
    smoothComposition data hcompact scalar hscalar hzero second
  let firstGradient := gradientSizeLp data hcompact (first - anchor)
  let secondGradient := gradientSizeLp data hcompact (second - anchor)
  let difference := WeightedScalarComposition.weightedDifference (deriv scalar)
    (hscalar.continuous_deriv (by simp)) bound hbound
    (gradientSizeLp data hcompact anchor)
    (valueLp data hcompact first) (valueLp data hcompact second)
  let majorant : Lp ℝ 2 data.volume := bound • firstGradient + bound • secondGradient + |difference|
  have hmajorant : ∀ᵐ point ∂data.volume, majorant point =
      bound * gradientSize data hcompact (first - anchor) point +
        bound * gradientSize data hcompact (second - anchor) point +
        |deriv scalar ((toSmooth data hcompact first : M → ℝ) point) -
          deriv scalar ((toSmooth data hcompact second : M → ℝ) point)| *
            gradientSize data hcompact anchor point := by
    filter_upwards [Lp.coeFn_add (bound • firstGradient + bound • secondGradient) |difference|,
      Lp.coeFn_add (bound • firstGradient) (bound • secondGradient),
      Lp.coeFn_smul bound firstGradient, Lp.coeFn_smul bound secondGradient,
      Lp.coeFn_abs difference,
      gradientSizeLp_ae data hcompact (first - anchor),
      gradientSizeLp_ae data hcompact (second - anchor),
      gradientSizeLp_ae data hcompact anchor,
      valueLp_ae data hcompact first, valueLp_ae data hcompact second,
      WeightedScalarComposition.weightedDifference_ae (deriv scalar)
        (hscalar.continuous_deriv (by simp)) bound hbound
        (gradientSizeLp data hcompact anchor)
        (valueLp data hcompact first) (valueLp data hcompact second)]
      with point hsum hsum' hsmul hsmul' habs hfirst hsecond hanchor hvalue hvalue' hdifference
    change (bound • firstGradient + bound • secondGradient + |difference|) point = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum hsum' hsmul hsmul'
    rw [hsum, hsum', hsmul, hsmul', habs]
    change bound * gradientSizeLp data hcompact (first - anchor) point +
      bound * gradientSizeLp data hcompact (second - anchor) point + |difference point| = _
    rw [hfirst, hsecond, hdifference, hvalue, hvalue', hanchor, abs_mul,
      abs_of_nonneg (show 0 ≤ gradientSize data hcompact anchor point from
        data.tangentNorm_nonneg _ _)]
  have hgradient : ‖gradientSizeLp data hcompact output‖ ≤ ‖majorant‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [gradientSizeLp_ae data hcompact output, hmajorant]
      with point houtput hmajorantPoint
    rw [houtput, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ gradientSize data hcompact output point from
        data.tangentNorm_nonneg _ _)]
    calc
      gradientSize data hcompact output point ≤
          bound * gradientSize data hcompact (first - anchor) point +
            bound * gradientSize data hcompact (second - anchor) point +
            |deriv scalar ((toSmooth data hcompact first : M → ℝ) point) -
              deriv scalar ((toSmooth data hcompact second : M → ℝ) point)| *
                gradientSize data hcompact anchor point :=
        smoothComposition_fixed_anchor_gradient_bound data hcompact scalar hscalar hzero
          bound hbound first second anchor point
      _ = majorant point := hmajorantPoint.symm
      _ ≤ ‖majorant point‖ := le_abs_self _
  have hmajorantNorm : ‖majorant‖ ≤ bound * ‖first - anchor‖ + bound * ‖second - anchor‖ +
      ‖difference‖ := by
    calc
      ‖majorant‖ ≤ ‖bound • firstGradient + bound • secondGradient‖ + ‖|difference|‖ :=
        norm_add_le _ _
      _ ≤ (‖bound • firstGradient‖ + ‖bound • secondGradient‖) + ‖difference‖ := by
        rw [norm_abs_eq_norm]
        exact add_le_add (norm_add_le _ _) le_rfl
      _ = bound * ‖firstGradient‖ + bound * ‖secondGradient‖ + ‖difference‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hboundNonnegative]
      _ ≤ _ := add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_left (gradientSizeLp_norm_le data hcompact _) hboundNonnegative)
          (mul_le_mul_of_nonneg_left (gradientSizeLp_norm_le data hcompact _) hboundNonnegative)) le_rfl
  calc
    ‖output‖ ≤ ‖valueLp data hcompact output‖ + ‖gradientSizeLp data hcompact output‖ :=
      norm_le_value_gradient_sum data hcompact output
    _ ≤ bound * ‖first - second‖ +
        (bound * ‖first - anchor‖ + bound * ‖second - anchor‖ + ‖difference‖) :=
      add_le_add
        (smoothComposition_value_norm_sub_le data hcompact scalar hscalar hzero bound hbound first second)
        (hgradient.trans hmajorantNorm)
    _ = _ := by ring

end EnergyGenerator

namespace IntrinsicH1

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

theorem smoothComposition_cauchy_at_completion
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (limit : IntrinsicH1 data domain hcompact) :
    Cauchy (Filter.map
      (fun function : EnergyGenerator data domain hcompact =>
        (EnergyGenerator.smoothComposition data hcompact scalar hscalar hzero function :
          IntrinsicH1 data domain hcompact))
      (Filter.comap (fun function : EnergyGenerator data domain hcompact =>
        (function : IntrinsicH1 data domain hcompact)) (𝓝 limit))) := by
  let embed : EnergyGenerator data domain hcompact → IntrinsicH1 data domain hcompact :=
    fun function => function
  let transform : EnergyGenerator data domain hcompact → IntrinsicH1 data domain hcompact :=
    fun function => EnergyGenerator.smoothComposition data hcompact scalar hscalar hzero function
  let approaching := Filter.comap embed (𝓝 limit)
  let valueLimit := valueMap data hcompact limit
  have hdense : IsDenseInducing embed := UniformSpace.Completion.isDenseInducing_coe
  letI : NeBot approaching := hdense.comap_nhds_neBot limit
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance, ?_⟩
  intro epsilon hepsilon
  let delta := epsilon / (16 * (bound + 1))
  have hpositive : 0 < bound + 1 := by linarith
  have hdelta : 0 < delta := div_pos hepsilon (mul_pos (by norm_num) hpositive)
  have hdeltaIdentity : 16 * (bound + 1) * delta = epsilon := by
    dsimp only [delta]
    exact mul_div_cancel₀ epsilon (ne_of_gt (mul_pos (by norm_num) hpositive))
  obtain ⟨anchor, hanchor⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt limit hdelta
  let weight := EnergyGenerator.gradientSizeLp data hcompact anchor
  let weighted : EnergyGenerator data domain hcompact → Lp ℝ 2 data.volume := fun function =>
    WeightedScalarComposition.weightedDifference (deriv scalar)
      (hscalar.continuous_deriv (by simp)) bound hbound weight
      (EnergyGenerator.valueLp data hcompact function) valueLimit
  have hvalue : Tendsto (EnergyGenerator.valueLp data hcompact) approaching (𝓝 valueLimit) := by
    have h := (valueMap data hcompact).continuous.continuousAt.tendsto.comp
      (show Tendsto embed approaching (𝓝 limit) from tendsto_comap)
    simpa only [Function.comp_def, embed, valueMap_coe, valueLimit] using h
  have hweighted : Tendsto weighted approaching (𝓝 0) := by
    have h := (WeightedScalarComposition.weightedDifference_continuous (deriv scalar)
      (hscalar.continuous_deriv (by simp)) bound hboundNonnegative hbound weight valueLimit).tendsto.comp hvalue
    simpa only [Function.comp_def, weighted,
      WeightedScalarComposition.weightedDifference_self] using h
  have hsmall : ∀ᶠ function in approaching,
      dist (embed function) limit < delta ∧ ‖weighted function‖ < epsilon / 8 := by
    have hnear : ∀ᶠ function in approaching, dist (embed function) limit < delta :=
      (show Tendsto embed approaching (𝓝 limit) from tendsto_comap).eventually
        (ball_mem_nhds limit hdelta)
    have hweightSmall : ∀ᶠ function in approaching, ‖weighted function‖ < epsilon / 8 := by
      have hnorm : Tendsto (fun function => ‖weighted function‖) approaching (𝓝 (0 : ℝ)) := by
        simpa only [norm_zero] using hweighted.norm
      exact hnorm.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < epsilon / 8))
    exact hnear.and hweightSmall
  let good : Set (EnergyGenerator data domain hcompact) :=
    {function | dist (embed function) limit < delta ∧ ‖weighted function‖ < epsilon / 8}
  refine ⟨transform '' good, ?_, ?_⟩
  · apply Filter.mem_map.mpr
    exact Filter.mem_of_superset hsmall (fun function hfunction => ⟨function, hfunction, rfl⟩)
  · rintro _ ⟨first, hfirst, rfl⟩ _ ⟨second, hsecond, rfl⟩
    have hfirstNear := hfirst.1
    have hsecondNear := hsecond.1
    have hpair : ‖first - second‖ ≤ 2 * delta := by
      have h := dist_triangle (embed first) limit (embed second)
      rw [dist_comm limit (embed second)] at h
      change dist (first : IntrinsicH1 data domain hcompact) second ≤ _ at h
      rw [UniformSpace.Completion.dist_eq, dist_eq_norm] at h
      linarith
    have hfirstAnchor : ‖first - anchor‖ ≤ 2 * delta := by
      have h := dist_triangle (embed first) limit (embed anchor)
      change dist (first : IntrinsicH1 data domain hcompact) anchor ≤ _ at h
      rw [UniformSpace.Completion.dist_eq, dist_eq_norm] at h
      linarith
    have hsecondAnchor : ‖second - anchor‖ ≤ 2 * delta := by
      have h := dist_triangle (embed second) limit (embed anchor)
      change dist (second : IntrinsicH1 data domain hcompact) anchor ≤ _ at h
      rw [UniformSpace.Completion.dist_eq, dist_eq_norm] at h
      linarith
    have hweightedPair :
        ‖WeightedScalarComposition.weightedDifference (deriv scalar)
          (hscalar.continuous_deriv (by simp)) bound hbound weight
          (EnergyGenerator.valueLp data hcompact first)
          (EnergyGenerator.valueLp data hcompact second)‖ ≤
            ‖weighted first‖ + ‖weighted second‖ := by
      rw [WeightedScalarComposition.weightedDifference_split (deriv scalar)
        (hscalar.continuous_deriv (by simp)) bound hbound weight
        (EnergyGenerator.valueLp data hcompact first)
        (EnergyGenerator.valueLp data hcompact second) valueLimit]
      exact norm_sub_le _ _
    have hestimate := EnergyGenerator.smoothComposition_fixed_anchor_norm_bound
      data hcompact scalar hscalar hzero bound hboundNonnegative hbound first second anchor
    change dist
      (EnergyGenerator.smoothComposition data hcompact scalar hscalar hzero first :
        IntrinsicH1 data domain hcompact)
      (EnergyGenerator.smoothComposition data hcompact scalar hscalar hzero second :
        IntrinsicH1 data domain hcompact) < epsilon
    rw [UniformSpace.Completion.dist_eq, dist_eq_norm]
    have hfirstBound := mul_le_mul_of_nonneg_left hfirstAnchor hboundNonnegative
    have hsecondBound := mul_le_mul_of_nonneg_left hsecondAnchor hboundNonnegative
    have hpairBound := mul_le_mul_of_nonneg_left hpair hboundNonnegative
    have hboundDelta := mul_nonneg hboundNonnegative hdelta.le
    have hdeltaNonnegative := hdelta.le
    nlinarith [hfirst.2, hsecond.2]

def smoothComposition
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0) :
    IntrinsicH1 data domain hcompact → IntrinsicH1 data domain hcompact :=
  UniformSpace.Completion.isDenseInducing_coe.extend
    (fun function : EnergyGenerator data domain hcompact =>
      (EnergyGenerator.smoothComposition data hcompact scalar hscalar hzero function :
        IntrinsicH1 data domain hcompact))

theorem smoothComposition_continuous
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound) :
    Continuous (smoothComposition data hcompact scalar hscalar hzero) :=
  UniformSpace.Completion.isDenseInducing_coe.continuous_extend_of_cauchy
    (smoothComposition_cauchy_at_completion data hcompact scalar hscalar hzero
      bound hboundNonnegative hbound)

theorem smoothComposition_coe
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : EnergyGenerator data domain hcompact) :
    smoothComposition data hcompact scalar hscalar hzero function =
      (EnergyGenerator.smoothComposition data hcompact scalar hscalar hzero function :
        IntrinsicH1 data domain hcompact) := by
  apply UniformSpace.Completion.isDenseInducing_coe.extend_eq'
  intro limit
  exact CompleteSpace.complete (smoothComposition_cauchy_at_completion data hcompact
    scalar hscalar hzero bound hboundNonnegative hbound limit)

theorem smoothComposition_norm_le
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : IntrinsicH1 data domain hcompact) :
    ‖smoothComposition data hcompact scalar hscalar hzero function‖ ≤ bound * ‖function‖ := by
  have hcontinuous := smoothComposition_continuous data hcompact scalar hscalar hzero
    bound hboundNonnegative hbound
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_le hcontinuous.norm (continuous_const.mul continuous_norm)
  · intro generator
    rw [smoothComposition_coe data hcompact scalar hscalar hzero
      bound hboundNonnegative hbound generator,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact EnergyGenerator.smoothComposition_norm_le data hcompact scalar hscalar hzero
      bound hboundNonnegative hbound generator

theorem smoothComposition_value_ae
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : IntrinsicH1 data domain hcompact) :
    (valueMap data hcompact (smoothComposition data hcompact scalar hscalar hzero function) : M → ℝ)
      =ᵐ[data.volume] fun point => scalar (valueMap data hcompact function point) := by
  have hlipschitz : LipschitzWith ⟨bound, hboundNonnegative⟩ scalar := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    have hmean := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun value _ => hscalar.differentiable (by simp) value)
      (fun value _ => by simpa only [Real.norm_eq_abs] using hbound value)
      (mem_univ second) (mem_univ first)
    change ‖scalar first - scalar second‖ ≤ bound * ‖first - second‖
    exact hmean
  have hequal : valueMap data hcompact (smoothComposition data hcompact scalar hscalar hzero function) =
      hlipschitz.compLp hzero (valueMap data hcompact function) := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_eq
        ((valueMap data hcompact).continuous.comp
          (smoothComposition_continuous data hcompact scalar hscalar hzero
            bound hboundNonnegative hbound))
        ((hlipschitz.continuous_compLp hzero).comp (valueMap data hcompact).continuous)
    · intro generator
      rw [smoothComposition_coe data hcompact scalar hscalar hzero
        bound hboundNonnegative hbound generator, valueMap_coe, valueMap_coe]
      apply Lp.ext
      filter_upwards [EnergyGenerator.valueLp_ae data hcompact
        (EnergyGenerator.smoothComposition data hcompact scalar hscalar hzero generator),
        hlipschitz.coeFn_compLp hzero (EnergyGenerator.valueLp data hcompact generator),
        EnergyGenerator.valueLp_ae data hcompact generator]
        with point hcomposed hlp hvalue
      rw [hcomposed, hlp]
      change scalar ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) point) =
        scalar (EnergyGenerator.valueLp data hcompact generator point)
      rw [hvalue]
  rw [hequal]
  exact hlipschitz.coeFn_compLp hzero (valueMap data hcompact function)

end IntrinsicH1

end ManifoldMixedGraph

end JSPPenrose
