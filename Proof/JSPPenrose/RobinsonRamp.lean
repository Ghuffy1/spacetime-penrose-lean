import JSPPenrose.WindowOutermost
import JSPPenrose.CollarRamp

/-! Primitives and derivatives of translated transitions for the static flux tests. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

variable {δ a b c s k : ℝ}

def primitive (t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, Real.smoothTransition y

lemma primitive_deriv (s : ℝ) : HasDerivAt primitive (Real.smoothTransition s) s := by
  have h := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ _).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    (h.stronglyMeasurableAtFilter volume (𝓝 s)) h.continuousAt

lemma primitive_convex : ConvexOn ℝ univ primitive := by
  apply Monotone.convexOn_univ_of_deriv (fun x => (primitive_deriv x).differentiableAt)
  rw [show deriv primitive = Real.smoothTransition from funext fun t => (primitive_deriv t).deriv]
  exact Real.smoothTransition.monotone

lemma primitive_zero (hs : s ≤ 0) : primitive s = 0 := by
  calc
    _ = ∫ _y in (0 : ℝ)..s, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact Real.smoothTransition.zero_of_nonpos (ht.2.trans (max_le le_rfl hs))
    _ = _ := by simp

lemma primitive_after (hs : 1 ≤ s) : primitive s = primitive 1 + (s - 1) := by
  have h := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ _).continuous
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 1)
    (h.intervalIntegrable 1 s)]
  congr 1
  calc
    _ = ∫ _y in (1 : ℝ)..s, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact Real.smoothTransition.one_of_one_le ((le_min le_rfl hs).trans ht.1)
    _ = _ := by simp

lemma primitive_one : 0 ≤ primitive 1 := by
  exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => Real.smoothTransition.nonneg t

def theta (a δ s : ℝ) : ℝ := Real.smoothTransition ((s - a) / δ)
def rho (a δ s : ℝ) : ℝ := δ * primitive ((s - a) / δ)
def density (a δ : ℝ) := deriv (theta a δ)

lemma theta_smooth (a δ : ℝ) : ContDiff ℝ ∞ (theta a δ) := by
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)

lemma theta_deriv (a δ s : ℝ) : HasDerivAt (theta a δ) (density a δ s) s :=
  ((theta_smooth a δ).differentiable (by simp) s).hasDerivAt

lemma density_cont (a δ : ℝ) : Continuous (density a δ) :=
  ((theta_smooth a δ).continuous_deriv (by simp))

lemma density_nonneg (a s : ℝ) (hd : 0 < δ) : 0 ≤ density a δ s := by
  apply Monotone.deriv_nonneg
  intro x y h
  exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right h a) hd.le)

lemma theta_left (hd : 0 < δ) (h : s ≤ a) : theta a δ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le)

lemma theta_right (hd : 0 < δ) (h : a + δ ≤ s) : theta a δ s = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))

lemma density_band (hd : 0 < δ) (h : density a δ s ≠ 0) : s ∈ Icc a (a + δ) := by
  constructor
  · by_contra! hs
    exact h ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds hs).mono fun _ ht => theta_left hd (le_of_lt ht))).deriv
  · by_contra! hs
    exact h ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      ((lt_mem_nhds hs).mono fun _ ht => theta_right hd (le_of_lt ht))).deriv

lemma rho_deriv (a s : ℝ) (hd : 0 < δ) : HasDerivAt (rho a δ) (theta a δ s) s := by
  have h := ((primitive_deriv ((s - a) / δ)).comp s
    (((hasDerivAt_id' s).sub_const a).div_const δ)).const_mul δ
  convert h using 1
  · rfl
  unfold theta
  field_simp

lemma rho_left (hd : 0 < δ) (h : s ≤ a) : rho a δ s = 0 := by
  rw [rho, primitive_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le), mul_zero]

lemma rho_right (hd : 0 < δ) (h : a + δ ≤ s) :
    rho a δ s = (s - a) + δ * (primitive 1 - 1) := by
  rw [rho, primitive_after ((le_div_iff₀ hd).mpr (by linarith))]
  field_simp
  ring

end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
