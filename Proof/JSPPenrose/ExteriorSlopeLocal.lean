import JSPPenrose.ExteriorSlopeAbsorption
import JSPPenrose.ExteriorPick

/-! The selected length scale gives a bound on the original ball without any gradient hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {A : TensorField} {p : SpatialPoint} {R b F : ℝ} {u : SpatialPoint → ℝ}

theorem local_jet_size {x : SpatialPoint} {B : SpatialPoint → ℝ} {K M r : ℝ} {f z : SpatialPoint → ℝ}
    (hr : 0 < r) (hK : 0 < K) (hM : 0 < M) (hb : 0 ≤ b)
    (hs : r*b ≤ threshold K) (he : estimate K M (r*b) < threshold K)
    (hc : ∀ y ∈ closedBall x r, JetBound A f z y K (B y))
    (hv : ∀ y ∈ closedBall x r, |z y| ≤ M ∧ ‖grad f y‖ ≤ M)
    (hg : ∀ y ∈ closedBall x r, 0 ≤ B y ∧ B y ≤ b) :
    r * jetSize f z x ≤ 2 * estimate K M (r*b) := by
  let H := jetSize f z
  have hH : ContinuousOn H (closedBall x r) := fun y hy =>
    (jet_size_continuous (hc y hy).f_C3 (hc y hy).z_C2).continuousWithinAt
  rcases (jet_size_nonneg f z x).eq_or_lt with hx|hx
  · rw [← hx,mul_zero]
    unfold estimate
    positivity
  obtain ⟨y,d,hd,hdr,hp,hx',hy,hm⟩ := select_center (H:=H) hr hH hx
  have h₁ : d*H y ≤ estimate K M (r*b) := by
    refine absorb_radius hK hd hp hb hdr hs he ?_
    intro R hR hRd hsmall
    have sub := closedBall_subset_closedBall (x:=y) hRd
    have sub' := sub.trans hy
    exact joint_slope (p:=y) (B:=B) (f:=f) (z:=z) (A:=A) (a:=b+2*H y)
      hR hK.le hM (by positivity) (fun w hw => hc w (sub' hw)) (fun w hw => hv w (sub' hw))
      (fun w hw => ⟨(hg w (sub' hw)).1,add_le_add (hg w (sub' hw)).2 (hm w (sub hw))⟩) hsmall
  exact hx'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ (by norm_num))

end JSPPenrose.FixedProfileJet.Exterior
