import JSPPenrose.EndJetRay

/-! Join distant points through a perpendicular radius using four outward rays. Each base point stays in the given range of radii. -/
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


lemma perpendicular (x y : E) (hr : 0 < r) :
    ∃ z : E, ‖z‖ = r ∧ ⟪x,z⟫ = 0 ∧ ⟪y,z⟫ = 0 := by
  let A : E →ₗ[ℝ] ℝ × ℝ := ((innerSL ℝ x).prod (innerSL ℝ y)).toLinearMap
  have h : LinearMap.ker A ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_prod,SpatialPoint])
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have he : (⟪x,v⟫,⟪y,v⟫) = (0,0) := LinearMap.mem_ker.mp hv
  have hp := norm_pos_iff.mpr hne
  refine ⟨(r / ‖v‖) • v,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  · rw [real_inner_smul_right,(Prod.mk.inj he).1,mul_zero]
  rw [real_inner_smul_right,(Prod.mk.inj he).2,mul_zero]

lemma reach (h : 0 ≤ ⟪x,y⟫) (hy : 0 < ‖y‖) :
    ∃ v : E, Ray x v ∧ x + ‖y‖ • v = x + y := by
  refine ⟨‖y‖⁻¹ • y,⟨?_,?_⟩,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hy.ne']
  · rw [real_inner_smul_right]
    exact mul_nonneg (by positivity) h
  rw [smul_inv_smul₀ hy.ne']

omit [NormedSpace ℝ G] in
lemma turns {S : Set E} {f : E → G} (hr : 0 < r)
    (hs : ∀ z : E, ‖z‖ = r → z ∈ S)
    (h : ∀ z ∈ S, ∀ v, Ray z v → ∀ t : ℝ, 0 ≤ t → ‖f (z+t • v) - f z‖ ≤ C)
    (hx : x ∈ S) (hy : y ∈ S) (px : 0 < ‖x‖) (py : 0 < ‖y‖) :
    ‖f x - f y‖ ≤ 4 * C := by
  obtain ⟨z,hz,hxz,hyz⟩ := perpendicular x y hr
  have ha (w : E) (hw : w ∈ S) (hp : 0 < ‖w‖) (he : ⟪w,z⟫ = 0) :
      ‖f w - f z‖ ≤ C+C := by
    obtain ⟨u,hu,heu⟩ := reach he.ge (hz.symm ▸ hr : 0 < ‖z‖)
    obtain ⟨v,hv,hev⟩ := reach (show 0 ≤ ⟪z,w⟫ by rw [real_inner_comm,he]) hp
    have h1 := h w hw u hu _ (norm_nonneg z)
    have h2 := h z (hs z hz) v hv _ hp.le
    rw [heu,norm_sub_rev] at h1
    rw [hev,add_comm z w] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
  exact (norm_sub_le_norm_sub_add_norm_sub (f x) (f z) (f y)).trans
    ((add_le_add (ha x hx px hxz) ((norm_sub_rev _ _).le.trans
    (ha y hy py hyz))).trans_eq (by ring))

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
