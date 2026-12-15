import JSPPenrose.BrayHalfScaledBands

/-! Poincaré estimates with means anchored in a specified subshell. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}


theorem band_poincare (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ C > (0:ℝ), ∀ R > (0:ℝ), ∀ f : SpatialPoint → ℝ, ContDiff ℝ ∞ f →
      ∃ m, osc (band (R*b) (R*c)) f m ≤ C * R^2 * energy (band (R*a) (R*d)) f := by
  let W := {x : SpatialPoint | a < ‖x‖ ∧ ‖x‖ < d}
  let U := {x : SpatialPoint | b ≤ ‖x‖ ∧ ‖x‖ ≤ c}
  have hW : W ⊆ band a d := fun _ hx => ⟨hx.1,hx.2.le⟩
  have hU : U ⊆ W := fun _ hx => ⟨hab.trans_le hx.1,hx.2.trans_lt hcd⟩
  have ho : IsOpen W := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  obtain ⟨x,hx⟩ := exists_norm_eq SpatialPoint (ha.trans hab.le)
  have hx' : x ∈ W := by
    change a < ‖x‖ ∧ ‖x‖ < d
    rw [hx]
    exact ⟨hab,hbc.trans hcd⟩
  obtain ⟨C,hC,h⟩ := compact_estimate ho ((band_bdd a d).subset hW)
    (isPreconnected_norm_annulus _ _ ha) hx' hU (isCompact_norm_band b c)
  refine ⟨C,hC,fun R hR f hf => ?_⟩
  have hrf : ContDiff ℝ ∞ (fun x => f (R • x)) := hf.comp (contDiff_id.const_smul R)
  obtain ⟨m,hm⟩ := h _ hrf
  have he := energy_mono (band_bdd _ _) hrf hW
  have hu : band b c ⊆ U := fun _ hy => ⟨hy.1.le,hy.2⟩
  have hc := osc_mono (isCompact_norm_band _ _).isBounded hrf.continuous m hu
  have H := hc.trans (hm.trans (mul_le_mul_of_nonneg_left he hC.le))
  rw [scale_osc hR, scale_energy hR hf] at H
  refine ⟨m,(mul_le_mul_iff_right₀ (inv_pos.mpr (pow_pos hR 3))).mp ?_⟩
  convert H using 1
  ring

theorem majorize_by_anchor (hu : Bornology.IsBounded U) (hv : V ⊆ U)
    (hp : 0 < volume.real V) (hf : Continuous f) (a b : ℝ) :
    osc U f a ≤ 2 * (osc U f b + volume.real U *
      (2 / volume.real V * (osc V f a + osc U f b))) := by
  have h := means (hu.subset hv) hf a b
  have hd : (a-b)^2 ≤ 2 / volume.real V * (osc V f a + osc U f b) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (osc_mono hu hf b hv))
      (by norm_num))
  exact (osc_shift hu hf a b).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd measureReal_nonneg)) (by norm_num))

end JSPPenrose.BrayHalf.Shell
