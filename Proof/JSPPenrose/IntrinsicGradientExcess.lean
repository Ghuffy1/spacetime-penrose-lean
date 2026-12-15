module

public import JSPPenrose.IntrinsicGradientMagnitude

/-! The positive gradient excess is a continuous L2 function of the intrinsic H1 element. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance gradientExcessMeasurableSpace : MeasurableSpace M := borel M
local instance gradientExcessBorelSpace : BorelSpace M := ⟨rfl⟩

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

def gradientExcess (bound : ℝ) (function : IntrinsicH1 data domain hcompact) : Lp ℝ 2 data.volume :=
  (gradientMagnitude data hcompact function -
    bound • compactRestrictionLp data (closure domain) hcompact (fun _ => 1) continuous_const) ⊔ 0

theorem gradientExcess_continuous (bound : ℝ) :
    Continuous (gradientExcess data hcompact bound) :=
  ((gradientMagnitude_continuous data hcompact).sub continuous_const).sup continuous_const

theorem gradientExcess_ae (bound : ℝ) (hbound : 0 ≤ bound)
    (function : IntrinsicH1 data domain hcompact) :
    (gradientExcess data hcompact bound function : M → ℝ) =ᵐ[data.volume]
      fun point => max (gradientMagnitude data hcompact function point - bound) 0 := by
  let unit := compactRestrictionLp data (closure domain) hcompact (fun _ => 1) continuous_const
  have hunit : (unit : M → ℝ) =ᵐ[data.volume] (closure domain).indicator (fun _ => 1) :=
    compactRestrictionLp_ae data (closure domain) hcompact (fun _ => 1) continuous_const
  have hthreshold : (bound • unit : Lp ℝ 2 data.volume) =ᵐ[data.volume]
      (closure domain).indicator (fun _ => bound) := by
    filter_upwards [Lp.coeFn_smul bound unit, hunit] with point hscaled hunitPoint
    rw [hscaled, Pi.smul_apply, smul_eq_mul, hunitPoint]
    by_cases hpoint : point ∈ closure domain
    · simp only [indicator_of_mem hpoint, mul_one]
    · simp only [indicator_of_notMem hpoint, mul_zero]
  filter_upwards [Lp.coeFn_sup
      (gradientMagnitude data hcompact function - bound • unit) 0,
    Lp.coeFn_sub (gradientMagnitude data hcompact function) (bound • unit),
    Lp.coeFn_zero ℝ 2 data.volume, hthreshold,
    gradientMagnitude_zero_off_closure data hcompact function]
    with point hsup hsub hzero hthresholdPoint houtside
  change ((gradientMagnitude data hcompact function - bound • unit) ⊔
    (0 : Lp ℝ 2 data.volume)) point = _
  simp only [hsup, Pi.sup_apply, hsub, Pi.sub_apply, hzero, Pi.zero_apply, hthresholdPoint]
  by_cases hpoint : point ∈ closure domain
  · rw [indicator_of_mem hpoint]
  · rw [indicator_of_notMem hpoint, houtside hpoint]
    simp only [sub_zero, max_self, zero_sub, max_eq_right (neg_nonpos.mpr hbound)]

theorem gradientExcess_coe_ae (bound : ℝ) (hbound : 0 ≤ bound)
    (function : EnergyGenerator data domain hcompact) :
    (gradientExcess data hcompact bound function : M → ℝ) =ᵐ[data.volume]
      fun point => max (EnergyGenerator.gradientSize data hcompact function point - bound) 0 := by
  filter_upwards [gradientExcess_ae data hcompact bound hbound function,
    EnergyGenerator.gradientSizeLp_ae data hcompact function] with point hexcess hsize
  rw [gradientMagnitude_coe, hsize] at hexcess
  exact hexcess

theorem gradientExcess_eq_zero (bound : ℝ) (hbound : 0 ≤ bound)
    (function : IntrinsicH1 data domain hcompact)
    (hgradient : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact function point ≤ bound) :
    gradientExcess data hcompact bound function = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [gradientExcess_ae data hcompact bound hbound function, hgradient]
    with point hexcess hpoint
  simpa only [Pi.zero_apply, hexcess, max_eq_right (sub_nonpos.mpr hpoint)]

theorem gradientExcess_norm_sq (bound : ℝ) (hbound : 0 ≤ bound)
    (function : IntrinsicH1 data domain hcompact) :
    ‖gradientExcess data hcompact bound function‖ ^ 2 =
      ∫ point, (max (gradientMagnitude data hcompact function point - bound) 0) ^ 2 ∂data.volume := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gradientExcess_ae data hcompact bound hbound function] with point hpoint
  rw [hpoint, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem gradientExcess_coe_norm_sq (bound : ℝ) (hbound : 0 ≤ bound)
    (function : EnergyGenerator data domain hcompact) :
    ‖gradientExcess data hcompact bound function‖ ^ 2 =
      ∫ point, (max (EnergyGenerator.gradientSize data hcompact function point - bound) 0) ^ 2 ∂data.volume := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gradientExcess_coe_ae data hcompact bound hbound function] with point hpoint
  rw [hpoint, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
