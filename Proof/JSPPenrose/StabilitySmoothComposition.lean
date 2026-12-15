import JSPPenrose.StabilityGeneratorComposition
import JSPPenrose.IntrinsicSmoothComposition

/-!
Smooth scalar composition on the actual intrinsic surface H1
completion, constructed from the fixed-anchor generator estimate.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance stabilitySmoothCompositionInstance0 : MeasurableSpace M := borel M
local instance stabilitySmoothCompositionInstance1 : BorelSpace M := ⟨rfl⟩
local instance stabilitySmoothCompositionInstance2 : MeasurableSpace S := borel S
local instance stabilitySmoothCompositionInstance3 : BorelSpace S := ⟨rfl⟩

namespace EnergyGenerator

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)

theorem smoothComposition_value_norm_sub_le
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (first second : EnergyGenerator surface data) :
    ‖valueLp surface data (smoothComposition surface data scalar hscalar hzero first -
        smoothComposition surface data scalar hscalar hzero second)‖ ≤
      bound * ‖first - second‖ := by
  have hvalue :
      ‖valueLp surface data (smoothComposition surface data scalar hscalar hzero first -
          smoothComposition surface data scalar hscalar hzero second)‖ ≤
        bound * ‖valueLp surface data (first - second)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [valueLp_ae surface data
      (smoothComposition surface data scalar hscalar hzero first -
        smoothComposition surface data scalar hscalar hzero second),
      valueLp_ae surface data (first - second)] with point hcomposed hraw
    rw [hcomposed, hraw, Real.norm_eq_abs, Real.norm_eq_abs]
    exact smoothComposition_value_sub_le surface data scalar hscalar hzero bound hbound
      first second point
  have hnonnegative : 0 ≤ bound := (abs_nonneg (deriv scalar 0)).trans (hbound 0)
  exact hvalue.trans (mul_le_mul_of_nonneg_left (valueLp_norm_le surface data _) hnonnegative)

theorem smoothComposition_fixed_anchor_norm_bound
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (first second anchor : EnergyGenerator surface data) :
    ‖smoothComposition surface data scalar hscalar hzero first -
        smoothComposition surface data scalar hscalar hzero second‖ ≤
      bound * ‖first - second‖ + bound * ‖first - anchor‖ + bound * ‖second - anchor‖ +
        ‖WeightedScalarComposition.weightedDifference (deriv scalar)
          (hscalar.continuous_deriv (by simp)) bound hbound
          (gradientSizeLp surface data anchor)
          (valueLp surface data first) (valueLp surface data second)‖ := by
  let output := smoothComposition surface data scalar hscalar hzero first -
    smoothComposition surface data scalar hscalar hzero second
  let firstGradient := gradientSizeLp surface data (first - anchor)
  let secondGradient := gradientSizeLp surface data (second - anchor)
  let difference := WeightedScalarComposition.weightedDifference (deriv scalar)
    (hscalar.continuous_deriv (by simp)) bound hbound
    (gradientSizeLp surface data anchor)
    (valueLp surface data first) (valueLp surface data second)
  let majorant : Lp ℝ 2 (surface.inducedAreaMeasure data) :=
    bound • firstGradient + bound • secondGradient + |difference|
  have hmajorant : ∀ᵐ point ∂surface.inducedAreaMeasure data, majorant point =
      bound * gradientSize surface data (first - anchor) point +
        bound * gradientSize surface data (second - anchor) point +
        |deriv scalar ((toSmooth surface data first : S → ℝ) point) -
          deriv scalar ((toSmooth surface data second : S → ℝ) point)| *
            gradientSize surface data anchor point := by
    filter_upwards [Lp.coeFn_add (bound • firstGradient + bound • secondGradient) |difference|,
      Lp.coeFn_add (bound • firstGradient) (bound • secondGradient),
      Lp.coeFn_smul bound firstGradient, Lp.coeFn_smul bound secondGradient,
      Lp.coeFn_abs difference,
      gradientSizeLp_ae surface data (first - anchor),
      gradientSizeLp_ae surface data (second - anchor),
      gradientSizeLp_ae surface data anchor,
      valueLp_ae surface data first, valueLp_ae surface data second,
      WeightedScalarComposition.weightedDifference_ae (deriv scalar)
        (hscalar.continuous_deriv (by simp)) bound hbound
        (gradientSizeLp surface data anchor)
        (valueLp surface data first) (valueLp surface data second)]
      with point hsum hsum' hsmul hsmul' habs hfirst hsecond hanchor hvalue hvalue' hdifference
    change (bound • firstGradient + bound • secondGradient + |difference|) point = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum hsum' hsmul hsmul'
    rw [hsum, hsum', hsmul, hsmul', habs]
    change bound * gradientSizeLp surface data (first - anchor) point +
      bound * gradientSizeLp surface data (second - anchor) point + |difference point| = _
    rw [hfirst, hsecond, hdifference, hvalue, hvalue', hanchor, abs_mul,
      abs_of_nonneg (show 0 ≤ gradientSize surface data anchor point from
        gradientSize_nonneg surface data anchor point)]
  have hgradient : ‖gradientSizeLp surface data output‖ ≤ ‖majorant‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [gradientSizeLp_ae surface data output, hmajorant]
      with point houtput hmajorantPoint
    rw [houtput, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ gradientSize surface data output point from
        gradientSize_nonneg surface data output point)]
    calc
      gradientSize surface data output point ≤
          bound * gradientSize surface data (first - anchor) point +
            bound * gradientSize surface data (second - anchor) point +
            |deriv scalar ((toSmooth surface data first : S → ℝ) point) -
              deriv scalar ((toSmooth surface data second : S → ℝ) point)| *
                gradientSize surface data anchor point :=
        smoothComposition_fixed_anchor_gradient_bound surface data scalar hscalar hzero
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
          (mul_le_mul_of_nonneg_left (gradientSizeLp_norm_le surface data _) hboundNonnegative)
          (mul_le_mul_of_nonneg_left (gradientSizeLp_norm_le surface data _) hboundNonnegative)) le_rfl
  calc
    ‖output‖ ≤ ‖valueLp surface data output‖ + ‖gradientSizeLp surface data output‖ :=
      norm_le_value_gradient_sum surface data output
    _ ≤ bound * ‖first - second‖ +
        (bound * ‖first - anchor‖ + bound * ‖second - anchor‖ + ‖difference‖) :=
      add_le_add
        (smoothComposition_value_norm_sub_le surface data scalar hscalar hzero bound hbound first second)
        (hgradient.trans hmajorantNorm)
    _ = _ := by ring

end EnergyGenerator

namespace H1

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)

theorem smoothComposition_cauchy_at_completion
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (limit : H1 surface data) :
    Cauchy (Filter.map
      (fun function : EnergyGenerator surface data =>
        (EnergyGenerator.smoothComposition surface data scalar hscalar hzero function :
          H1 surface data))
      (Filter.comap (fun function : EnergyGenerator surface data =>
        (function : H1 surface data)) (𝓝 limit))) := by
  let embed : EnergyGenerator surface data → H1 surface data :=
    fun function => function
  let transform : EnergyGenerator surface data → H1 surface data :=
    fun function => EnergyGenerator.smoothComposition surface data scalar hscalar hzero function
  let approaching := Filter.comap embed (𝓝 limit)
  let valueLimit := valueMap surface data limit
  have hdense : IsDenseInducing embed := UniformSpace.Completion.isDenseInducing_coe
  let : NeBot approaching := hdense.comap_nhds_neBot limit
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
  let weight := EnergyGenerator.gradientSizeLp surface data anchor
  let weighted : EnergyGenerator surface data → Lp ℝ 2 (surface.inducedAreaMeasure data) := fun function =>
    WeightedScalarComposition.weightedDifference (deriv scalar)
      (hscalar.continuous_deriv (by simp)) bound hbound weight
      (EnergyGenerator.valueLp surface data function) valueLimit
  have hvalue : Tendsto (EnergyGenerator.valueLp surface data) approaching (𝓝 valueLimit) := by
    have h := (valueMap surface data).continuous.continuousAt.tendsto.comp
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
  let good : Set (EnergyGenerator surface data) :=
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
      change dist (first : H1 surface data) second ≤ _ at h
      rw [UniformSpace.Completion.dist_eq, dist_eq_norm] at h
      linarith
    have hfirstAnchor : ‖first - anchor‖ ≤ 2 * delta := by
      have h := dist_triangle (embed first) limit (embed anchor)
      change dist (first : H1 surface data) anchor ≤ _ at h
      rw [UniformSpace.Completion.dist_eq, dist_eq_norm] at h
      linarith
    have hsecondAnchor : ‖second - anchor‖ ≤ 2 * delta := by
      have h := dist_triangle (embed second) limit (embed anchor)
      change dist (second : H1 surface data) anchor ≤ _ at h
      rw [UniformSpace.Completion.dist_eq, dist_eq_norm] at h
      linarith
    have hweightedPair :
        ‖WeightedScalarComposition.weightedDifference (deriv scalar)
          (hscalar.continuous_deriv (by simp)) bound hbound weight
          (EnergyGenerator.valueLp surface data first)
          (EnergyGenerator.valueLp surface data second)‖ ≤
            ‖weighted first‖ + ‖weighted second‖ := by
      rw [WeightedScalarComposition.weightedDifference_split (deriv scalar)
        (hscalar.continuous_deriv (by simp)) bound hbound weight
        (EnergyGenerator.valueLp surface data first)
        (EnergyGenerator.valueLp surface data second) valueLimit]
      exact norm_sub_le _ _
    have hestimate := EnergyGenerator.smoothComposition_fixed_anchor_norm_bound
      surface data scalar hscalar hzero bound hboundNonnegative hbound first second anchor
    change dist
      (EnergyGenerator.smoothComposition surface data scalar hscalar hzero first :
        H1 surface data)
      (EnergyGenerator.smoothComposition surface data scalar hscalar hzero second :
        H1 surface data) < epsilon
    rw [UniformSpace.Completion.dist_eq, dist_eq_norm]
    have hfirstBound := mul_le_mul_of_nonneg_left hfirstAnchor hboundNonnegative
    have hsecondBound := mul_le_mul_of_nonneg_left hsecondAnchor hboundNonnegative
    have hpairBound := mul_le_mul_of_nonneg_left hpair hboundNonnegative
    have hboundDelta := mul_nonneg hboundNonnegative hdelta.le
    have hdeltaNonnegative := hdelta.le
    nlinarith [hfirst.2, hsecond.2]

def smoothComposition
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0) :
    H1 surface data → H1 surface data :=
  UniformSpace.Completion.isDenseInducing_coe.extend
    (fun function : EnergyGenerator surface data =>
      (EnergyGenerator.smoothComposition surface data scalar hscalar hzero function :
        H1 surface data))

theorem smoothComposition_continuous
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound) :
    Continuous (smoothComposition surface data scalar hscalar hzero) :=
  UniformSpace.Completion.isDenseInducing_coe.continuous_extend_of_cauchy
    (smoothComposition_cauchy_at_completion surface data scalar hscalar hzero
      bound hboundNonnegative hbound)

theorem smoothComposition_coe
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : EnergyGenerator surface data) :
    smoothComposition surface data scalar hscalar hzero function =
      (EnergyGenerator.smoothComposition surface data scalar hscalar hzero function :
        H1 surface data) := by
  apply UniformSpace.Completion.isDenseInducing_coe.extend_eq'
  intro limit
  exact CompleteSpace.complete (smoothComposition_cauchy_at_completion surface data
    scalar hscalar hzero bound hboundNonnegative hbound limit)

theorem smoothComposition_norm_le
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : H1 surface data) :
    ‖smoothComposition surface data scalar hscalar hzero function‖ ≤ bound * ‖function‖ := by
  have hcontinuous := smoothComposition_continuous surface data scalar hscalar hzero
    bound hboundNonnegative hbound
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_le hcontinuous.norm (continuous_const.mul continuous_norm)
  · intro generator
    rw [smoothComposition_coe surface data scalar hscalar hzero
      bound hboundNonnegative hbound generator,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact EnergyGenerator.smoothComposition_norm_le surface data scalar hscalar hzero
      bound hboundNonnegative hbound generator

theorem smoothComposition_value_ae
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value : ℝ, |deriv scalar value| ≤ bound)
    (function : H1 surface data) :
    (valueMap surface data (smoothComposition surface data scalar hscalar hzero function) : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point => scalar (valueMap surface data function point) := by
  have hlipschitz : LipschitzWith ⟨bound, hboundNonnegative⟩ scalar := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    have hmean := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun value _ => hscalar.differentiable (by simp) value)
      (fun value _ => by simpa only [Real.norm_eq_abs] using hbound value)
      (mem_univ second) (mem_univ first)
    change ‖scalar first - scalar second‖ ≤ bound * ‖first - second‖
    exact hmean
  have hequal : valueMap surface data (smoothComposition surface data scalar hscalar hzero function) =
      hlipschitz.compLp hzero (valueMap surface data function) := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_eq
        ((valueMap surface data).continuous.comp
          (smoothComposition_continuous surface data scalar hscalar hzero
            bound hboundNonnegative hbound))
        ((hlipschitz.continuous_compLp hzero).comp (valueMap surface data).continuous)
    · intro generator
      rw [smoothComposition_coe surface data scalar hscalar hzero
        bound hboundNonnegative hbound generator, valueMap_coe, valueMap_coe]
      apply Lp.ext
      filter_upwards [EnergyGenerator.valueLp_ae surface data
        (EnergyGenerator.smoothComposition surface data scalar hscalar hzero generator),
        hlipschitz.coeFn_compLp hzero (EnergyGenerator.valueLp surface data generator),
        EnergyGenerator.valueLp_ae surface data generator]
        with point hcomposed hlp hvalue
      rw [hcomposed, hlp]
      change scalar ((EnergyGenerator.toSmooth surface data generator : S → ℝ) point) =
        scalar (EnergyGenerator.valueLp surface data generator point)
      rw [hvalue]
  rw [hequal]
  exact hlipschitz.coeFn_compLp hzero (valueMap surface data function)


end H1

end

end JSPPenrose.SurfaceEnergy
