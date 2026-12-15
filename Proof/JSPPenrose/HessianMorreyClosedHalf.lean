module
public import JSPPenrose.HessianMorreyUnit

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Filter Set Metric LocalLpFreezing
open scoped ContDiff Topology NNReal ENNReal

/-- Two unit balls tangent from above compare the gradients at any pair of
nearby points of the closed half-space, including two distinct boundary points. -/
theorem upper_gradient_quarter_of_upper_hessian_four :
    ∃ C ≥ (0:ℝ), ∀ (a : ℝ) (u : SpatialPoint → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
    ∀ T : ℝ, (∫ y in {x : SpatialPoint | a<x 0}, ‖iteratedFDeriv ℝ 2 u y‖^4) ≤ T →
    ∀ x : SpatialPoint, a≤x 0 → ∀ y : SpatialPoint, a≤y 0 → dist x y ≤ 1/2 →
      dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ C*(1+T)*dist x y^(1/4:ℝ) := by
  obtain ⟨C,hC⟩ := derivative_quarter_holder_on_unit_in_set
  refine ⟨C*((3:ℝ)^(1/4:ℝ)+(2:ℝ)^(1/4:ℝ)),by positivity,?_⟩
  intro a u hu hc T hT x hx y hy hd
  let n := spatialDirection (0:SpatialIndex)
  let S := {z : SpatialPoint | a<z 0}
  let d := dist x y
  let z := y+(2*d) • n
  have hn : ‖n‖=1 := by simp [n,spatialDirection]
  have hn0 : n 0=1 := by simp [n,spatialDirection]
  have hd0 : 0≤d := dist_nonneg
  have ht0 : 0≤T := (integral_nonneg (fun _ => by positivity)).trans hT
  have hD : 0≤ (C:ℝ)*(1+T) := by positivity
  have hsub (t : SpatialPoint) (ht : a≤t 0) : ball (t+n) 1 ⊆ S := by
    intro b hb
    have hnlt : ‖b-(t+n)‖<1 := by simpa only [mem_ball,dist_eq_norm] using hb
    have hcoord : |(b-(t+n)) 0| ≤ ‖b-(t+n)‖ := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (b-(t+n)) 0)
    simp only [PiLp.sub_apply,PiLp.add_apply,hn0] at hcoord
    change a<b 0
    linarith only [ht,neg_abs_le (b 0-(t 0+1)),hcoord,hnlt]
  have htang (t : SpatialPoint) : t∈closedBall (t+n) 1 := by simp [mem_closedBall,dist_eq_norm,hn]
  have hshift (t : SpatialPoint) : dist (t+(2*d)•n) (t+n)=1-2*d := by
    rw [dist_add_left,dist_eq_norm,←one_smul ℝ n,smul_smul,mul_one,←sub_smul,norm_smul,hn,mul_one,
      Real.norm_eq_abs,abs_of_nonpos (by linarith only [hd] : 2*d-1≤0)]
    ring
  have hxz : z∈closedBall (x+n) 1 := by
    have h := dist_triangle z (x+(2*d)•n) (x+n)
    rw [hshift,show dist z (x+(2*d)•n)=d by simp [z,d,dist_comm y x]] at h
    exact mem_closedBall.mpr (by linarith only [h,hd0])
  have hyz : z∈closedBall (y+n) 1 := mem_closedBall.mpr ((hshift y).le.trans (by linarith))
  have hdy : dist y z=2*d := by simp [z,dist_eq_norm,norm_smul,hn,abs_of_nonneg hd0,hd0]
  have hdx : dist x z≤3*d := by linarith only [dist_triangle x y z,hdy,show dist x y=d from rfl]
  have h₁ := hC u hu hc S T hT (x+n) (hsub x hx) x (htang x) z hxz
  have h₂ := hC u hu hc S T hT (y+n) (hsub y hy) y (htang y) z hyz
  rw [hdy,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hd0] at h₂
  have hd₁ := Real.rpow_le_rpow dist_nonneg hdx (by norm_num : (0:ℝ)≤1/4)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hd0] at hd₁
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hd₁ hD)
  have htri := dist_triangle (fderiv ℝ u x) (fderiv ℝ u z) (fderiv ℝ u y)
  rw [dist_comm (fderiv ℝ u z) (fderiv ℝ u y)] at htri
  change _ ≤ _*_*d^_
  linarith only [htri,h₁',h₂]

/-- The interior estimate uses the same closed-ball embedding and the whole-space
energy of a compact cutoff, with no preassigned continuity modulus. -/
theorem whole_gradient_quarter_of_hessian_four :
    ∃ C ≥ (0:ℝ), ∀ (u : SpatialPoint → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
    ∀ T : ℝ, (∫ y, ‖iteratedFDeriv ℝ 2 u y‖^4) ≤ T →
    ∀ x y : SpatialPoint, dist x y≤1 →
      dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ C*(1+T)*dist x y^(1/4:ℝ) := by
  obtain ⟨C,hC⟩ := derivative_quarter_holder_on_unit_in_set
  exact ⟨C,C.coe_nonneg,fun u hu hc T hT x y hxy => hC u hu hc univ T (by simpa using hT)
    x (subset_univ _) x (mem_closedBall_self zero_le_one) y (mem_closedBall.mpr (dist_comm y x ▸ hxy))⟩

end JSPPenrose.FixedProfileJet
