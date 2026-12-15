import JSPPenrose.BrayHalfCheapAnnulus

/-! Propagation of the selected constants to the asymptotic transition region. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t h ρ : ℝ}


def transition (R : ℝ) := band (R/2) R

theorem coarse_shift (hR : 0 < R) (hρ : 0 < ρ) (hr : R*ρ ≤ r)
    (hu : r ≤ R) (hv : Bornology.IsBounded U) (hv' : side r ⊆ U)
    (hq : volume.real U = R^3 * q) (hf : Continuous f) (hm : low r f m ≤ X) (hn : osc U f a ≤ Y) :
    osc U f m ≤ 2 * (Y + (2 * q / (ρ^3 * volume.real (side 1))) * (R^2*X+Y)) := by
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hv₁ := side_pos (by norm_num : (0:ℝ) < 1)
  have hv₂ := side_pos hr'
  have hvol : volume.real (side r) = r^3 * volume.real (side 1) := by
    unfold side
    rw [scale_vol hr']
    simp only [one_mul]
  have hp : 0 ≤ q := nonneg_of_mul_nonneg_right
    (hq ▸ measureReal_nonneg (μ:=volume) (s:=U)) (by positivity : 0 < R^3)
  have hc : volume.real U * (2 / volume.real (side r)) ≤
      2 * q / (ρ^3 * volume.real (side 1)) := by
    have hl := pow_le_pow_left₀ (by positivity : 0 ≤ R*ρ) hr 3
    rw [hq,hvol]
    field_simp
    rw [mul_pow] at hl
    nlinarith [mul_le_mul_of_nonneg_right hl hp]
  have hx : 0 ≤ X := (low_nn _ _ _).trans hm
  have hb : osc (side r) f m ≤ R^2 * X := by
    refine ((div_le_iff₀ (by positivity : 0 < r^2)).mp hm).trans ?_
    rw [mul_comm X]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr'.le hu 2) hx
  refine (majorize_by_anchor hv hv' hv₂ hf m a).trans ?_
  rw [← mul_assoc (volume.real U)]
  exact mul_le_mul_of_nonneg_left (add_le_add hn (mul_le_mul hc (add_le_add hb hn)
    (add_nonneg (osc_nn _ _ _) (osc_nn _ _ _)) (by positivity))) (by norm_num)

theorem coarse (hρ : ρ ∈ Ioc (0:ℝ) (1/16)) (ht : 0 < t) :
    ∃ C > (0:ℝ), ∀ R r : ℝ, 0 < R → R*ρ ≤ r → r ≤ R →
      ∀ f : SpatialPoint → ℝ, ContDiff ℝ ∞ f → ∀ m X : ℝ, low r f m ≤ t*X →
        energy (band (R*ρ) (R*5)) f ≤ X →
        osc (transition R) f m ≤ C*R^2*X := by
  have hρ' := hρ.1
  have hρ'' := hρ.2
  obtain ⟨D,hD,h⟩ := band_poincare (a:=ρ) (b:=ρ*2) (c:=9/2) (d:=5)
    hρ'.le (by linarith) (by linarith) (by norm_num)
  let q := volume.real (band (ρ*2) (9/2))
  have hp : 0 ≤ q := measureReal_nonneg
  have hv := side_pos (by norm_num : (0:ℝ) < 1)
  refine ⟨2*(D+(2*q/(ρ^3*volume.real (side 1)))*(t+D)),by positivity,
    fun R r hR hl hu f hf m X hm hx => ?_⟩
  have hrl : 0 < R*ρ := by positivity
  have hi : side r ⊆ band (R*(ρ*2)) (R*(9/2)) := band_mono (by linarith) (by linarith)
  have hj : transition R ⊆ band (R*(ρ*2)) (R*(9/2)) :=
    band_mono (by nlinarith) (by linarith)
  obtain ⟨a,ha⟩ := h R hR f hf
  have hy := ha.trans (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ D*R^2))
  have hc := coarse_shift hR hρ' hl hu (band_bdd _ _) hi (scale_vol hR) hf.continuous hm hy
  refine (osc_mono (band_bdd _ _) hf.continuous m hj).trans (hc.trans_eq ?_)
  unfold q
  ring

end JSPPenrose.BrayHalf.Shell
