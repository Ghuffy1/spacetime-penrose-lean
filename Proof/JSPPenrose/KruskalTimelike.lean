import JSPPenrose.KruskalNormalSmooth

/-! Normalization, orthogonality and time orientation of the reconstructed normal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Kruskal
open SchwarzschildGraph
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000
variable {m l t : ℝ}

open ContinuousLinearMap
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 125000
variable {s : ℝ} {x : Space}

lemma timelike {v : Space} (h : bil m s v v = -1) : 0 < v.1.1 * v.1.2 := by
  by_contra! hn
  rw [bil_quad,square,mul_assoc] at h
  have he : 0 ≤ 16*m^2 / horizonFactor s ^ 2 := by positivity
  have hf := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he) hn
  have hp : 0 ≤ radiusOfNorm m s ^ 2 * ‖v.2‖ ^ 2 := by positivity
  linarith only [hf,h,hp]

lemma future_oriented {v : Space} (hm : 0 < m) (hu : x.1.1 < 0) (hv : 0 < x.1.2)
    (hn : bil m s v v = -1) (ht : bil m s (generator m x) v < 0) :
    0 < v.1.1 ∧ 0 < v.1.2 := by
  rcases (mul_pos_iff.mp (timelike hn)) with h|h
  · exact h
  obtain ⟨ha,hb⟩ := gen_pos hm hu hv
  have hp : 0 ≤ 8*m^2 / horizonFactor s ^ 2 := by positivity
  have hl := add_neg (mul_neg_of_pos_of_neg ha h.2) (mul_neg_of_pos_of_neg hb h.1)
  have he := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp) hl.le
  rw [bil,pair,show (generator m x).2 = 0 from rfl,inner_zero_left,mul_zero,add_zero,alpha] at ht
  exact False.elim (ht.not_ge he)

end Robinson.Kruskal
namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

namespace Matches
variable {n : Space} (h : D.Matches m g z)
include h

lemma perp (he : generator m (g z) = D.u z • n + fderiv ℝ g z (D.X z)) (v : SpatialPoint) :
    bil m (D.N z) n (fderiv ℝ g z v) = 0 := by
  have ha := h.dual v
  rw [he,bil_add,bil_smul,h.first] at ha
  exact (mul_eq_zero.mp (add_right_cancel (ha.trans (zero_add _).symm))).resolve_left h.lapse.ne'

lemma unit_time (hm : 0 < m)
    (he : generator m (g z) = D.u z • n + fderiv ℝ g z (D.X z)) :
    bil m (D.N z) (generator m (g z)) n = -D.u z := by
  have ha := generator_norm hm h.below h.norm
  rw [he,bil_add,bil_smul,← he,bil_symm _ _ n,bil_symm _ _ _ (generator m (g z)),h.dual] at ha
  apply mul_left_cancel₀ h.lapse.ne'
  unfold N at *
  nlinarith only [ha]

theorem normal (hm : 0 < m)
    (he : generator m (g z) = D.u z • n + fderiv ℝ g z (D.X z)) :
    bil m (D.N z) n n = -1 ∧ 0 < n.1.1 ∧ 0 < n.1.2 := by
  have ht := h.unit_time hm he
  have ha : bil m (D.N z) n n = -1 := by
    rw [he,bil_add,bil_smul,bil_symm _ _ (fderiv ℝ g z (D.X z)) n,h.perp he,add_zero] at ht
    apply mul_left_cancel₀ h.lapse.ne'
    rw [ht,mul_neg_one]
  exact ⟨ha,future_oriented hm h.sign.1 h.sign.2 ha (ht.trans_lt (neg_neg_of_pos h.lapse))⟩

end Matches
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
