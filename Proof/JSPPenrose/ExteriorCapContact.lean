import JSPPenrose.ExteriorRadialCovariant
import JSPPenrose.ExteriorAnnulus

/-! Comparison for either sign of the scaled trace in the exterior, with no lower bound on the ellipticity constant. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {D : Parameters} {U : Fields} {q : ℝ}

theorem no_cap_contact {x : SpatialPoint} {s b d : ℝ} (hx : 0 < ‖x‖) (hs : s ≠ 0)
    (hb : 0 < b) (hd : 0 < d) (hr : radialCondition d U.g x)
    (hτ : 0 < D.τ) (hg : (U.g x).PosDef)
    (hf : ContDiffAt ℝ 2 U.f x) (he : L (D.A U) U.f x = D.firstRhs U x)
    (hp : 0 < s * U.f x) :
    ¬ IsLocalMax (fun y => s * U.f y - b * radial d y) x := by
  intro hm
  have h₁ : ContDiffAt ℝ 2 (fun y => s * U.f y) x := contDiffAt_const.mul hf
  have h₂ : ContDiffAt ℝ 2 (fun y => b * radial d y) x :=
    contDiffAt_const.mul (radial_smooth d hx)
  have grad_eq := same_gradient h₁ h₂ hm
  have eq : grad U.f x = (b * (-d * radial (d+2) x * ‖x‖) / s) • (direction x).ofLp := by
    funext i
    have h := congrFun grad_eq i
    change partialD _ _ _ = partialD _ _ _ at h
    rw [grad_const_mul (hf.differentiableAt (by norm_num)),
      grad_const_mul ((radial_smooth d hx).differentiableAt (by norm_num))] at h
    have h' : s * grad U.f x i = b * grad (radial d) x i := h
    rw [grad_radial_axis _ hx,Pi.smul_apply,smul_eq_mul] at h'
    rw [Pi.smul_apply,smul_eq_mul]
    field_simp
    linarith only [h']
  have hn := radial_negative hd hx hr D eq
  have ha : (D.A U x).PosDef := tracePrincipal_posDef _ hg.inv _ _ _
  have h := covL_max U.g ha h₁ h₂ hm
  rw [D.signed_first U hf he,covL_scale _ _ (radial_smooth d hx)] at h
  exact (mul_pos (D.c_pos U hτ x) hp).not_ge (h.trans (mul_neg_of_pos_of_neg hb hn).le)

theorem exterior_max {u v : SpatialPoint → ℝ} {r : ℝ}
    (hu : ∀ x : SpatialPoint, r ≤ ‖x‖ → ContinuousAt u x)
    (hv : ∀ x : SpatialPoint, r ≤ ‖x‖ → ContinuousAt v x)
    (h₀ : ∀ x : SpatialPoint, ‖x‖ = r → u x ≤ v x)
    (ht : Tendsto (fun x => u x - v x) (cocompact SpatialPoint) (𝓝 0))
    (hm : ∀ x : SpatialPoint, r < ‖x‖ → v x < u x → ¬ IsLocalMax (fun y => u y - v y) x)
    {x : SpatialPoint} (hx : r ≤ ‖x‖) : u x ≤ v x := by
  by_contra! bad
  obtain ⟨K,hK,bound⟩ := mem_cocompact.mp (ht.eventually_lt_const (sub_pos.mpr bad))
  obtain ⟨s,_,hs⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨R,hR⟩ := exists_gt (max ‖x‖ s)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hR
  have hx' : x ∈ annulus r R := ⟨hx,h₁.le⟩
  have hc : ContinuousOn (fun y => u y - v y) (annulus r R) :=
    fun y hy => ((hu _ hy.1).sub (hv _ hy.1)).continuousWithinAt
  obtain ⟨y,hy,hmax⟩ := (annulus_compact r R).exists_isMaxOn ⟨x,hx'⟩ hc
  have hpos : v y < u y := sub_pos.mp ((sub_pos.mpr bad).trans_le (hmax hx'))
  have hlow : r < ‖y‖ := hy.1.lt_of_ne fun eq => hpos.not_ge (h₀ y eq.symm)
  have hup : ‖y‖ < R := by
    refine hy.2.lt_of_ne fun eq => ?_
    have hout : y ∉ K := fun h => (hs y h).not_gt (h₂.trans_eq eq.symm)
    have hh : u y - v y < u x - v x := bound hout
    exact hh.not_ge (hmax hx')
  apply hm y hlow hpos
  apply hmax.isLocalMax
  filter_upwards [continuous_norm.continuousAt.eventually_const_lt hlow,
    continuous_norm.continuousAt.eventually_lt_const hup] with z hz hz'
  exact ⟨hz.le,hz'.le⟩

end JSPPenrose.FixedProfileJet.Exterior
