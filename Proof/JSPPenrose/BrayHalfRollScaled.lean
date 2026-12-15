import JSPPenrose.BrayHalfRollProfile
import JSPPenrose.AMOuterFoldChart

/-! Scaled even germ and the two time derivatives at a rescaled parameter. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rounding
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {a b c d s t r u : ℝ}

open FixedProfileJet.ExhaustionData AMOuter

def roll (s t : ℝ) := s * shape (t/s)

theorem roll_smooth (s : ℝ) : ContDiff ℝ ∞ (roll s) :=
  contDiff_const.mul (shape_smooth.comp (contDiff_id.div_const s))

theorem roll_even (h : 0 < s) : ∀ᶠ t in 𝓝 (0:ℝ), roll s (-t) = roll s t := by
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr h) h] with t ht
  have ha : -1 ≤ t/s := (le_div_iff₀ h).mpr (by linarith only [ht.1])
  have hb : -1 ≤ -(t/s) := by
    have hl := (div_le_iff₀ h).mpr (show t ≤ 1*s by linarith only [ht.2])
    linarith
  rw [roll,roll,neg_div,shape_right ha,shape_right hb,rad_even]

theorem roll_late (hs : 0 < s) (h : 2*s ≤ |t|) : roll s t = t := by
  have hy : 2 ≤ |t/s| := by
    rw [abs_div,abs_of_pos hs,le_div_iff₀ hs]
    exact h
  rw [roll,shape_fixed hy,mul_div_cancel₀ _ hs.ne']

theorem roll_profile (hs : 0 < s) (hr : 2*s < r) : FoldProfile r (2*s) (roll s) := by
  refine ⟨by positivity,hr,roll_smooth s,roll_even hs,fun _ => roll_late hs,?_⟩
  intro t ht
  rcases le_total (2*s) |t| with h|h
  · rwa [roll_late hs h]
  apply abs_lt.mp
  have hy : |t/s| ≤ 2 := by
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact h
  rw [roll,abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (shape_bound hy) hs.le).trans_lt (by linarith)

theorem roll_jet (hs : 0 < s) (ht : 0 ≤ t) :
    roll s (s*t) = s*radius t ∧ deriv (roll s) (s*t) = velocity t ∧
    deriv (deriv (roll s)) (s*t) = acceleration t / s := by
  have hst : s*t/s = t := mul_div_cancel_left₀ _ hs.ne'
  have hz : ∀ᶠ x in 𝓝 (s*t), -1 < x/s :=
    (continuousAt_id.div_const s) (lt_mem_nhds
      (show -1 < id (s*t) / s by simp only [id,hst]; linarith))
  have he : roll s =ᶠ[𝓝 (s*t)] fun x => s * radius (x/s) := by
    filter_upwards [hz] with x hx
    rw [roll,shape_right (le_of_lt hx)]
  have hd : deriv (roll s) =ᶠ[𝓝 (s*t)] fun x => velocity (x/s) := by
    apply he.deriv.trans
    refine Eventually.of_forall fun x => ?_
    have H := ((rad_deriv (x/s)).comp x ((hasDerivAt_id' x).div_const s)).const_mul s
    exact H.deriv.trans (by field_simp [hs.ne'])
  have h₂ := (vel_deriv (s*t/s)).comp (s*t) ((hasDerivAt_id' (s*t)).div_const s)
  refine ⟨he.eq_of_nhds.trans (by rw [hst]),hd.eq_of_nhds.trans (by rw [hst]),?_⟩
  exact hd.deriv.eq_of_nhds.trans (h₂.deriv.trans (by rw [hst]; ring))
end JSPPenrose.BrayHalf.Rounding
