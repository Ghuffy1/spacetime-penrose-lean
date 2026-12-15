import JSPPenrose.RobinsonRamp

/-! Nonnegative smooth test functions concentrating their second derivatives at the two endpoints. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

variable {δ a b c s k : ℝ}

def blend (f : ℝ → ℝ → ℝ → ℝ) (δ s : ℝ) : ℝ :=
  ((2*δ) * f δ δ s - (1-3*δ) * f (1-4*δ) δ s + (1-5*δ) * f (1-2*δ) δ s) / (2*δ)

def tent := blend rho
def slope := blend theta
def bend := blend density

lemma blend_deriv {f g : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ a : ℝ, HasDerivAt (f a δ) (g a δ s) s) :
    HasDerivAt (blend f δ) (blend g δ s) s :=
  ((((h δ).const_mul _).sub ((h (1-4*δ)).const_mul _)).add
    ((h (1-2*δ)).const_mul _)).div_const _

lemma tent_deriv (hd : 0 < δ) (s : ℝ) : HasDerivAt (tent δ) (slope δ s) s :=
  blend_deriv fun a => rho_deriv a s hd

lemma slope_deriv (δ s : ℝ) : HasDerivAt (slope δ) (bend δ s) s :=
  blend_deriv fun a => theta_deriv a δ s

lemma bend_cont (δ : ℝ) : Continuous (bend δ) :=
  (((continuous_const.mul (density_cont _ _)).sub
    (continuous_const.mul (density_cont _ _))).add
    (continuous_const.mul (density_cont _ _))).div_const _

lemma tent_nonneg (hd : 0 < δ) (hu : δ ≤ 1 / 10) (s : ℝ) : 0 ≤ tent δ s := by
  have hp : 0 < 1 - 3*δ := by linarith
  have h := primitive_convex.2 (mem_univ ((s - δ) / δ)) (mem_univ ((s - (1-2*δ)) / δ))
    (show 0 ≤ 2*δ/(1-3*δ) by positivity)
    (show 0 ≤ (1-5*δ)/(1-3*δ) from div_nonneg (by linarith) hp.le)
    (by rw [← add_div, div_eq_iff hp.ne']; ring)
  simp only [smul_eq_mul] at h
  rw [show 2*δ/(1-3*δ) * ((s - δ) / δ) + (1-5*δ)/(1-3*δ) * ((s - (1-2*δ)) / δ)
      = (s - (1-4*δ)) / δ by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hp.ne']
        field_simp
        ring] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hp] at h
  unfold tent blend rho
  apply div_nonneg _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left h hd.le]

lemma tent_vanish (hd : 0 < δ) (hu : δ ≤ 1 / 10) (hs : s ∉ Icc δ (1 - δ)) :
    tent δ s = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hs
  unfold tent blend
  rcases hs with h|h
  · rw [rho_left hd h.le, rho_left hd (by linarith), rho_left hd (by linarith)]
    ring
  · rw [rho_right hd (by linarith), rho_right hd (by linarith), rho_right hd (by linarith)]
    ring

lemma tent_middle (hd : 0 < δ) (h : 2 * δ ≤ s) (h' : s ≤ 1 - 4*δ) :
    s - 2 * δ ≤ tent δ s := by
  unfold tent blend
  rw [rho_right hd (by linarith), rho_left hd h', rho_left hd (by linarith),
    le_div_iff₀ (by positivity : 0 < 2 * δ)]
  nlinarith only [mul_nonneg (sq_nonneg δ) primitive_one]

end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
