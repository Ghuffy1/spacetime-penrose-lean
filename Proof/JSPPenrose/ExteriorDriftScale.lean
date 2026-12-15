import JSPPenrose.ExteriorDriftRate
import JSPPenrose.ExteriorSlowRadius

/-! Normalize unknown second derivatives without presupposing any uniform bound on them. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {ι : Type} [Fintype ι] {V : ι → SpatialPoint → ℝ} {A : TensorField}

def driftScale (V : ι → SpatialPoint → ℝ) (x : SpatialPoint) : ℝ :=
  ‖x‖ / (1 + ‖x‖^3 * vSize V x)

theorem drift_range (V : ι → SpatialPoint → ℝ) (x : SpatialPoint) :
    0 ≤ driftScale V x ∧ |driftScale V x| ≤ ‖x‖ := by
  have hn := vSize_nonneg V x
  have hd : 0 ≤ driftScale V x := by unfold driftScale; positivity
  rw [abs_of_nonneg hd]
  exact ⟨hd,div_le_self (norm_nonneg _) (le_add_of_nonneg_right (by positivity))⟩

theorem drift_size (V : ι → SpatialPoint → ℝ) (i : ι) (j : SpatialIndex) :
    EndSmall (3/2) (fun x => driftScale V x • partialD j (V i) x) := by
  apply small_of_bound (C:=1) (by norm_num : (3:ℝ)/2 < 2)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  have hn := vSize_nonneg V x
  have hh : ‖partialD j (V i) x‖ ≤ vSize V x :=
    (norm_le_pi_norm (grad (V i) x) j).trans (norm_le_pi_norm (fun k => grad (V k) x) i)
  rw [norm_smul,Real.norm_of_nonneg (drift_range V x).1,radial,Real.rpow_neg hx.le,Real.rpow_two,
    ← div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left hh (drift_range V x).1).trans
  rw [driftScale,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only

theorem drift_weight {f : SpatialPoint → ℝ}
    (h : EndSmall 3 (fun x => driftScale V x • f x)) :
    ∀ᶠ x in cocompact SpatialPoint, |f x| ≤ (1/100000:ℝ)*(1/‖x‖^4 + vSize V x/‖x‖) := by
  have he := (small_iff.mp h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100000))
  filter_upwards [he,tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hh hx
  change ‖x‖^(3:ℝ) * ‖driftScale V x • f x‖ < (1/100000:ℝ) at hh
  rw [norm_smul,Real.norm_of_nonneg (drift_range V x).1,Real.norm_eq_abs,driftScale,
    Real.rpow_ofNat] at hh
  have hn := vSize_nonneg V x
  field_simp at hh ⊢
  linarith only [hh]

theorem drift_conclusion (ha : SlopeEnd A) {B : ℝ} (hb : 0 < B)
    (hc : ∀ᶠ x in cocompact SpatialPoint, ∀ i, ContDiffAt ℝ 2 (V i) x)
    (hv : ∀ᶠ x in cocompact SpatialPoint, ∀ i, |V i x| ≤ B/‖x‖^2)
    (he : ∀ i, EndSmall 3 (fun x => driftScale V x • L A (V i) x)) :
    ∀ᶠ x in cocompact SpatialPoint, vSize V x ≤ 20000*(4*B+1) / ‖x‖^3 :=
  drift_rate ha hb hc hv (eventually_all.mpr fun i => drift_weight (he i))

end JSPPenrose.FixedProfileJet.Exterior
