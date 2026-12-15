import JSPPenrose.EndJetFiniteRay
import JSPPenrose.EndJetTurns
import JSPPenrose.EndJetDeficit

/-! Causality on opposite outgoing rays rules out linear growth. The derivative estimate is uniform over every direction. -/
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


lemma affine (hx : r ≤ ‖x‖) (L : Ray x v) (ht : 0 ≤ t)
    (ha : ∀ s : ℝ, 0 ≤ s → ‖D F (x+s • v) - D F x‖ ≤ A) :
    ‖F (x+t • v) - t • D F x v - F x‖ ≤ A * t := by
  have h (s : ℝ) (hs : s ∈ Icc 0 t) :=
    (along (x := x) (v := v) (s := s)
      (H.diff (hx.trans (L.beyond hs.1)))).sub ((hasDerivAt_id' s).smul_const (D F x v))
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => F (x+s • v) - s • D F x v)
    (fun s hs => (h s hs).hasDerivWithinAt) (C := A)
    (fun s hs => by
      rw [one_smul,← sub_apply]
      exact ((D F (x+s • v) - D F x).le_opNorm v).trans
        (by rw [L.unit,mul_one]; exact ha s hs.1)) t (right_mem_Icc.mpr ht)
  simpa only [zero_smul,add_zero,sub_zero] using hh

lemma outgoing (hx : r ≤ ‖x‖) (L : Ray x v)
    (ha : ∀ s : ℝ, 0 ≤ s → ‖D F (x+s • v) - D F x‖ ≤ A) :
    deficit (D F x v) ≤ 3 * A := by
  apply cone_slope (f := fun s => F (x+s • v))
    (fun s hs => H.future _ (hx.trans (L.beyond hs)))
  intro s hs
  rw [zero_smul,add_zero]
  exact H.affine hx L hs ha

lemma sphere (hx : r ≤ ‖x‖)
    (ha : ∀ z : E, ‖z‖ = ‖x‖ → ∀ w, Ray z w → ∀ s : ℝ, 0 ≤ s → ‖D F (z+s • w) - D F z‖ ≤ A)
    (hn : 0 ≤ A) : ‖D F x‖ ≤ 11 * A := by
  have hp := H.positive hx
  have hnx := norm_neg x
  have ho : ‖D F x - D F (-x)‖ ≤ 4 * A :=
    turns (f := D F) (S := {z | ‖z‖ = ‖x‖}) hp (fun _ h => h) ha rfl hnx hp
      (by rwa [norm_neg])
  have he (v : E) (L : Ray x v) : ‖D F x v‖ ≤ 11 * A := by
    have L' : Ray (-x) (-v) := ⟨by rw [norm_neg,L.unit],by simpa using L.outward⟩
    have h := H.outgoing (hx.trans_eq hnx.symm) L' (ha _ hnx _ L')
    rw [map_neg] at h
    have hv := (D F x - D F (-x)).le_opNorm v
    rw [sub_apply,L.unit,mul_one] at hv
    exact (two_sides (H.outgoing hx L (ha _ rfl _ L)) h (hv.trans ho)).trans_eq (by ring)
  refine opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  rcases le_total 0 ⟪x,v⟫ with h|h
  · exact he v ⟨hv,h⟩
  simpa only [map_neg,norm_neg] using he (-v) ⟨by rwa [norm_neg],by rwa [inner_neg_right,neg_nonneg]⟩

lemma slope (hx : r ≤ ‖x‖) (he : ε ≤ 1 / 32)
    (hA : 0 ≤ A) (ha : ∀ z, ‖z‖ = ‖x‖ → size F z ≤ A) :
    ‖D F x‖ ≤ 352 * ε * A / Real.sqrt ‖x‖ := by
  rw [show 352 * ε * A / Real.sqrt ‖x‖ =
      11 * (8 * (ε * (4*A)) / Real.sqrt ‖x‖) by ring]
  apply H.sphere hx _ (by have := H.small; positivity)
  intro z hz v L t ht
  rw [← hz]
  have hr := hx.trans_eq hz.symm
  exact H.variation hr L ht (by positivity) fun s hs =>
    (H.ray_max hr L hs.1 he).trans (mul_le_mul_of_nonneg_left (ha z hz) (by norm_num))

end Window
end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
