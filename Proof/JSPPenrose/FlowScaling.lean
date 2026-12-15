import JSPPenrose.FlowTangent

/-! An exact exponential scaling formula for pullbacks by the local dilation flow. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow
set_option synthInstance.maxHeartbeats 240000

open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {Φ : E × ℝ → E} {x : E} {t : ℝ}

variable {a : E} {δ : ℝ}

structure Box (F : E → E) (Φ : E × ℝ → E) (a : E) (δ : ℝ) : Prop where
  pos : 0 < δ
  smooth : ∀ z ∈ ball (a,(0:ℝ)) δ, ContDiffAt ℝ ∞ Φ z
  initial : ∀ y ∈ ball a δ, Φ (y,0) = y
  field : ∀ z ∈ ball (a,(0:ℝ)) δ, DifferentiableAt ℝ F (Φ z)
  deriv : ∀ z ∈ ball (a,(0:ℝ)) δ, HasDerivAt (fun s => Φ (z.1,s)) (F (Φ z)) z.2

lemma exp_ode {r : ℝ → ℝ} {c : ℝ} (hδ : 0 < δ)
    (hd : ∀ t ∈ Ioo (-δ) δ, HasDerivAt r (c * r t) t) (ht : t ∈ Ioo (-δ) δ) :
    r t = Real.exp (c*t) * r 0 := by
  let f := fun t => r t / Real.exp (c*t)
  have he : ∀ u ∈ Ioo (-δ) δ, HasDerivAt f 0 u := by
    intro u hu
    have hex : HasDerivAt (fun v => Real.exp (c*v)) (Real.exp (c*u)*c) u := by
      simpa using ((hasDerivAt_id' u).const_mul c).exp
    convert (hd u hu).div hex (Real.exp_pos _).ne' using 1
    ring
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (he u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (he u hu).deriv) ht (show (0:ℝ) ∈ Ioo (-δ) δ from ⟨neg_neg_of_pos hδ,hδ⟩)
  simp only [f,mul_zero,Real.exp_zero,div_one] at h
  rw [(div_eq_iff (Real.exp_pos _).ne').mp h, mul_comm]

omit [NormedSpace ℝ E] in
lemma pair_mem (hx : x ∈ ball a δ) (ht : t ∈ Ioo (-δ) δ) : (x,t) ∈ ball (a,(0:ℝ)) δ := by
  rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
  exact max_lt hx (abs_lt.mpr ht)

namespace Box
variable (B : Box F Φ a δ)
include B

lemma tangent (hx : x ∈ ball a δ) (ht : t ∈ Ioo (-δ) δ) (v : E) :
    HasDerivAt (fun r => spatial Φ x r v)
      (fderiv ℝ F (Φ (x,t)) (spatial Φ x t v)) t := by
  have hp := pair_mem hx ht
  apply variation (B.smooth _ hp) (B.field _ hp)
  filter_upwards [isOpen_ball.mem_nhds hp] with z hz
  exact ⟨B.smooth _ hz,B.deriv _ hz⟩

theorem scale_metric (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hc : ∀ z ∈ ball (a,(0:ℝ)) δ, DifferentiableAt ℝ G (Φ z))
    (he : ∀ z ∈ ball (a,(0:ℝ)) δ, Homothetic F G (Φ z))
    (hx : x ∈ ball a δ) (ht : t ∈ Ioo (-δ) δ) (v w : E) :
    G (Φ (x,t)) (spatial Φ x t v) (spatial Φ x t w) = Real.exp (2*t) * G x v w := by
  let r := fun t => G (Φ (x,t)) (spatial Φ x t v) (spatial Φ x t w)
  have hd : ∀ t ∈ Ioo (-δ) δ, HasDerivAt r (2*r t) t := by
    intro s hs
    have hp := pair_mem hx hs
    have hv : HasDerivAt (fun t => Φ (x,t)) (F (Φ (x,s))) s := B.deriv _ hp
    have hg : HasDerivAt (fun t => G (Φ (x,t))) (fderiv ℝ G (Φ (x,s)) (F (Φ (x,s)))) s :=
      HasFDerivAt.comp_hasDerivAt (l := G) (l' := fderiv ℝ G (Φ (x,s)))
        (f := fun r => Φ (x,r)) s (hc (x,s) hp).hasFDerivAt hv
    have hj := (hg.clm_apply (B.tangent hx hs v)).clm_apply (B.tangent hx hs w)
    have hh := he _ hp (spatial Φ x s v) (spatial Φ x s w)
    rw [← show _ = 2 * r s from hh]
    exact hj
  have h₀ : r 0 = G x v w := by
    have hq : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos B.pos,B.pos⟩
    have hi := initial_derivative (B.smooth _ (pair_mem hx hq))
      (isOpen_ball.eventually_mem hx |>.mono B.initial)
    unfold r
    rw [hi,hi,B.initial _ hx]
  rw [← h₀]
  exact exp_ode B.pos hd ht

theorem scale_radius (R : E → ℝ)
    (hc : ∀ z ∈ ball (a,(0:ℝ)) δ, DifferentiableAt ℝ R (Φ z))
    (he : ∀ z ∈ ball (a,(0:ℝ)) δ, fderiv ℝ R (Φ z) (F (Φ z)) = R (Φ z))
    (hx : x ∈ ball a δ) (ht : t ∈ Ioo (-δ) δ) :
    R (Φ (x,t)) = Real.exp t * R x := by
  have hd : ∀ t ∈ Ioo (-δ) δ,
      HasDerivAt (fun r => R (Φ (x,r))) (1 * R (Φ (x,t))) t := by
    intro s hs
    have hp := pair_mem hx hs
    rw [one_mul,← he _ hp]
    exact (hc _ hp).hasFDerivAt.comp_hasDerivAt s (B.deriv _ hp)
  simpa only [one_mul,B.initial _ hx] using exp_ode B.pos hd ht

end Box
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
