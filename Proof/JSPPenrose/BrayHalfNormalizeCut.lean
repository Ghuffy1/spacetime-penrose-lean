import JSPPenrose.BrayHalfDatum

/-! Smooth truncations fixing the endpoints and costing asymptotically no energy. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfNormalizeCutMeas : MeasurableSpace M := borel M
local instance BrayHalfNormalizeCutBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


def normalizer (a : ℝ) : ℝ := approximation a a 1
def rise (a s : ℝ) : ℝ := approximation a a s / normalizer a
def trim (a s : ℝ) : ℝ := 1 - rise a (1 - rise a s)

theorem normalizer_bounds (ha : 0 < a) : normalizer a ∈ Icc (1-2*a) 1 := by
  unfold normalizer
  refine ⟨?_,(approximation_le_positivePart ha _).trans (max_le (sub_le_self _ ha.le) zero_le_one)⟩
  linarith only [le_max_left (1-a) (0:ℝ),positivePart_sub_width_le_approximation (level:=a) ha 1]

theorem normalizer_pos (ha : a ∈ Ioo (0:ℝ) (1/2)) : 0 < normalizer a := by
  linarith only [ha.2,(normalizer_bounds ha.1).1]

theorem normalizer_limit : Tendsto normalizer (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 - 2*x) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have ht : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,sub_zero] using (ht.const_mul 2).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ hx => (normalizer_bounds hx).1)
    ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ hx => (normalizer_bounds hx).2)

theorem rise_smooth (a : ℝ) : ContDiff ℝ ∞ (rise a) :=
  (approximation_contDiff a a).div_const _

theorem rise_deriv (a s : ℝ) : HasDerivAt (rise a) (slope a a s / normalizer a) s :=
  (approximation_hasDerivAt a a s).div_const _

theorem rise_mono (ha : a ∈ Ioo (0:ℝ) (1/2)) : Monotone (rise a) := by
  apply monotone_of_deriv_nonneg ((rise_smooth a).differentiable (by simp))
  intro s
  rw [(rise_deriv a s).deriv]
  exact div_nonneg (slope_nonneg _ _ _) (normalizer_pos ha).le

theorem rise_low (ha : 0 < a) (ht : t ≤ a) : rise a t = 0 := by
  rw [rise,approximation_zero_of_le ha ht,zero_div]

theorem rise_one (ha : a ∈ Ioo (0:ℝ) (1/2)) : rise a 1 = 1 := div_self (normalizer_pos ha).ne'

theorem rise_nonneg (ha : a ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) : 0 ≤ rise a t :=
  div_nonneg (approximation_nonneg ha.1 _) (normalizer_pos ha).le

theorem trim_smooth (a : ℝ) : ContDiff ℝ ∞ (trim a) :=
  contDiff_const.sub ((rise_smooth a).comp (contDiff_const.sub (rise_smooth a)))

theorem trim_deriv (a s : ℝ) : deriv (trim a) s =
    (slope a a (1-rise a s) / normalizer a) * (slope a a s / normalizer a) := by
  have h := ((rise_deriv a (1-rise a s)).comp s ((rise_deriv a s).const_sub 1)).const_sub 1
  unfold trim
  simpa only [comp_def,mul_neg,neg_neg] using h.deriv

theorem trim_bounds (ha : a ∈ Ioo (0:ℝ) (1/2)) (s : ℝ) : trim a s ∈ Icc (0:ℝ) 1 := by
  unfold trim
  exact ⟨sub_nonneg.mpr ((rise_mono ha (sub_le_self _ (rise_nonneg ha s))).trans
    (rise_one ha).le),sub_le_self _ (rise_nonneg ha _)⟩

theorem trim_zero (ha : a ∈ Ioo (0:ℝ) (1/2)) : trim a 0 = 0 := by
  rw [trim,rise_low ha.1 ha.1.le,sub_zero,rise_one ha,sub_self]

theorem trim_one (ha : a ∈ Ioo (0:ℝ) (1/2)) : trim a 1 = 1 := by
  rw [trim,rise_one ha,sub_self,rise_low ha.1 ha.1.le,sub_zero]

theorem trim_near_one (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    ∃ ε > (0:ℝ), ∀ s : ℝ, 1-s ≤ ε → s ≤ 1 → trim a s = 1 := by
  have h : ∀ᶠ s in 𝓝 (1:ℝ), 1-rise a s < a :=
    (continuous_const.sub (rise_smooth a).continuous).continuousAt.eventually
      (gt_mem_nhds (by change 1 - rise a 1 < a; rw [rise_one ha,sub_self]; exact ha.1))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε/2,half_pos hε,fun s hs hs' => ?_⟩
  have hh : s ∈ ball (1:ℝ) ε := by
    rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs')]
    linarith only [hε,hs]
  rw [trim,rise_low ha.1 (show 1-rise a s < a from hb hh).le,sub_zero]

theorem trim_bound (ha : a ∈ Ioo (0:ℝ) (1/2)) (s : ℝ) :
    |deriv (trim a) s| ≤ (normalizer a)⁻¹ ^ 2 := by
  have hp := normalizer_pos ha
  have h (x : ℝ) : slope a a x / normalizer a ∈ Icc (0:ℝ) (normalizer a)⁻¹ :=
    ⟨div_nonneg (slope_nonneg _ _ _) hp.le,by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (slope_le_one _ _ _)⟩
  rw [trim_deriv,abs_of_nonneg (mul_nonneg (h _).1 (h _).1),sq]
  exact mul_le_mul (h _).2 (h _).2 (h _).1 (by positivity)

theorem trim_limit (e : ℝ) :
    Tendsto (fun a => ((normalizer a)⁻¹ ^ 2)^2 * e) (𝓝[>] (0:ℝ)) (𝓝 e) := by
  simpa using (((normalizer_limit.inv₀ one_ne_zero).pow 2).pow 2).mul_const e

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

