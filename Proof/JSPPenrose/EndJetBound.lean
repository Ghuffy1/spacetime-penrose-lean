import JSPPenrose.EndJetSphere

/-! Absorb the outer maximum on a compact annulus into the maximum at its inner sphere with no prescribed growth at infinity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


namespace Window
variable (H : Window F r ε)
include H


omit H in
lemma radial_form (hr : 0 < r) (hx : r ≤ ‖x‖) :
    ∃ v : E, Ray (r • v) v ∧ ‖r • v‖ = r ∧ x = r • v + (‖x‖-r) • v := by
  let v := ‖x‖⁻¹ • x
  have hp := hr.trans_le hx
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  refine ⟨v,⟨hv,?_⟩,?_,?_⟩
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    positivity
  · rw [norm_smul,hv,mul_one,Real.norm_of_nonneg hr.le]
  rw [← add_smul,add_sub_cancel]
  exact (smul_inv_smul₀ hp.ne' x).symm

lemma sphere_bound : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖z‖ = r → ‖F z‖ ≤ C := by
  have hc : IsCompact {z : E | ‖z‖ = r} := by
    simpa only [Metric.sphere,dist_zero_right] using isCompact_sphere (0:E) r
  obtain ⟨B,hB⟩ := hc.bddAbove_image (f := fun z => ‖F z‖) (fun z hz =>
    (H.diff (show ‖z‖ = r from hz).ge).continuousAt.norm.continuousWithinAt)
  exact ⟨max 1 B,lt_max_of_lt_left one_pos,fun z hz => (hB ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩

theorem bounded (he : ε ≤ 1 / 16384) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, r ≤ ‖z‖ → ‖F z‖ ≤ C := by
  obtain ⟨M,hM,hm⟩ := H.sphere_bound
  refine ⟨2*M,by positivity,?_⟩
  intro x hx
  let S := {z : E | r ≤ ‖z‖ ∧ ‖z‖ ≤ ‖x‖}
  have hc : IsCompact S := by
    simpa! only [S,closedBall,dist_zero_right,Set.inter_def,Set.mem_ofPred_eq] using
      (isCompact_closedBall (0:E) ‖x‖).inter_left (isClosed_le continuous_const
        (show Continuous (fun z : E => ‖z‖) from continuous_norm))
  have hreg : ContinuousOn (fun z => ‖F z‖) S :=
    fun z hz => (H.diff hz.1).continuousAt.norm.continuousWithinAt
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn ⟨x,hx,le_rfl⟩ hreg
  apply le_trans (hmax (show x ∈ S from ⟨hx,le_rfl⟩))
  have hr := zero_lt_one.trans_le H.radius
  obtain ⟨v,L,hv,hv'⟩ := radial_form hr hy.1
  have hs (s : ℝ) (h : s ∈ Icc 0 (‖y‖-r)) : (r • v + s • v) ∈ S := by
    change r ≤ ‖_‖ ∧ ‖_‖ ≤ ‖x‖
    rw [← add_smul,norm_smul,L.unit,mul_one,Real.norm_of_nonneg (by linarith [h.1])]
    exact ⟨le_add_of_nonneg_right h.1,by linarith only [h.2,hy.2]⟩
  have hp := H.small
  have h := L.controlled (hr.trans_eq hv.symm) (sub_nonneg.mpr hy.1)
    (C := 704 * ε * ‖F y‖) (by positivity) (fun s h => H.diff (hs s h).1)
    (fun s h => H.scaled (hs s h).1 he (fun z hz =>
      hmax (show z ∈ S from ⟨(hs s h).1.trans_eq hz.symm,hz.le.trans (hs s h).2⟩)))
  rw [← hv',hv] at h
  have hh := h.trans (div_le_self (by positivity) (Real.one_le_sqrt.mpr H.radius))
  change ‖F y‖ ≤ 2*M
  linarith only [hh,hm _ hv,norm_le_norm_sub_add (F y) (F (r • v)),
    mul_le_mul_of_nonneg_right he (norm_nonneg (F y)),norm_nonneg (F y)]

end Window
end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
