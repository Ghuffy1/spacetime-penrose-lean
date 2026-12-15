import JSPPenrose.ExteriorSlopeLocal
import JSPPenrose.ExteriorSlopeIdentity

/-! Small-amplitude interior gradient estimate for finite systems with a common elliptic principal operator and quadratic growth. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {ι : Type} [Fintype ι] {A : TensorField} {V : ι → SpatialPoint → ℝ}
  {x : SpatialPoint} {K b M R r : ℝ}

def vSize (V : ι → SpatialPoint → ℝ) (x : SpatialPoint) := ‖fun i => grad (V i) x‖

structure VectorBound (A : TensorField) (V : ι → SpatialPoint → ℝ)
    (x : SpatialPoint) (K b : ℝ) : Prop where
  smooth : ∀ i, ContDiffAt ℝ 2 (V i) x
  regular : DifferentiableAt ℝ A x
  positive : (A x).PosDef
  close : ‖A x-1‖ ≤ 1/1000
  change_A : ∀ v, ‖fderiv ℝ A x (spatialDirection v)‖ ≤ K * (b + vSize V x)
  equation : ∀ i, |L A (V i) x| ≤ K * (b + vSize V x)^2

theorem vSize_nonneg (V : ι → SpatialPoint → ℝ) (x : SpatialPoint) :
    0 ≤ vSize V x := norm_nonneg _

theorem VectorBound.continuous (h : VectorBound A V x K b) :
    ContinuousAt (vSize V) x := by
  apply ContinuousAt.norm
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    ((h.smooth i).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const

theorem vector_slope {a : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hc : ∀ y ∈ closedBall x R, VectorBound A V y K b)
    (hv : ∀ y ∈ closedBall x R, ∀ i, |V i y| ≤ M)
    (hg : ∀ y ∈ closedBall x R, b + vSize V y ≤ a)
    (hs : 3000*R*(K*a) ≤ 1) :
    R * vSize V x ≤ 4020 * (M + K*(R*a)^2) := by
  have h : SlopeBall A x R := by
    refine slope_of_derivative hR (mul_nonneg hK.le ha) hs (fun y hy => (hc y hy).close)
      (fun y hy => (hc y hy).regular) (fun y hy i => ?_)
    exact ((hc y hy).change_A i).trans (mul_le_mul_of_nonneg_left (hg y hy) hK.le)
  have h₁ : 0 < M/R^2 := by positivity
  have h₂ : 0 ≤ K*a^2 := by positivity
  have h₃ : M/R^2*R^2 = M := div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')
  have test (i : ι) : SlopeTest A x R (M/R^2) (K*a^2) (V i) := by
    refine ⟨h₁,h₂,fun y hy => (hc y hy).smooth i,fun y hy => (hv y hy i).trans_eq h₃.symm,?_⟩
    exact fun y hy => ((hc y hy).equation i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg hb (vSize_nonneg _ _)) (hg y hy) _) hK.le)
  have hh : vSize V x ≤ 2010 * (M/R^2 + K*a^2) * R := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    exact ((fderiv ℝ (V i) x).le_of_opNorm_le (h.gradient (test i)) (spatialDirection j)).trans_eq
      (by rw [unit_direction,mul_one])
  refine (mul_le_mul_of_nonneg_left hh hR.le).trans ?_
  have eq : R*(2010*(M/R^2+K*a^2)*R) = 2010*(M + K*(R*a)^2) := by field_simp
  rw [eq]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem local_vector_gradient
    (hr : 0 < r) (hK : 0 < K) (hM : 0 < M) (hb : 0 ≤ b)
    (hs : r*b ≤ threshold K) (he : estimate K M (r*b) < threshold K)
    (hc : ∀ y ∈ closedBall x r, VectorBound A V y K b)
    (hv : ∀ y ∈ closedBall x r, ∀ i, |V i y| ≤ M) :
    r * vSize V x ≤ 2 * estimate K M (r*b) := by
  let H := vSize V
  have hH : ContinuousOn H (closedBall x r) := fun y hy => (hc y hy).continuous.continuousWithinAt
  rcases (vSize_nonneg V x).eq_or_lt with hx|hx
  · rw [← hx,mul_zero]
    unfold estimate
    positivity
  obtain ⟨y,d,hd,hdr,hp,hx',hy,hm⟩ := select_center (H:=H) hr hH hx
  have h₁ : d*H y ≤ estimate K M (r*b) := by
    refine absorb_radius hK hd hp hb hdr hs he ?_
    intro R hR hRd hsmall
    have sub := closedBall_subset_closedBall (x:=y) hRd
    have sub' := sub.trans hy
    exact vector_slope (a:=b+2*H y) hR hK hM hb (by positivity)
      (fun w hw => hc w (sub' hw)) (fun w hw => hv w (sub' hw))
      (fun w hw => add_le_add le_rfl (hm w (sub hw))) hsmall
  exact hx'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ (by norm_num))

end JSPPenrose.FixedProfileJet.Exterior
