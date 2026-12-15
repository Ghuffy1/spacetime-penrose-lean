import JSPPenrose.PartialHolderDerivative

/-! A uniform difference-quotient estimate near the closure of an arbitrary
open region. The sample segment lies wholly inside the region, while its
derivative can be tested at points on either side of the boundary. -/
noncomputable section
namespace JSPPenrose
open Set Metric Filter
open scoped Topology
set_option maxHeartbeats 900000

theorem local_jet_interpolation (x : SpatialPoint) (S : Set SpatialPoint)
    (op : IsOpen S) (atEdge : x ∈ closure S)
    {R α K η : ℝ} (hR : 0 < R) (ha : 0 < α) (hk : 0 ≤ K) (he : 0 < η) :
    ∃ r > (0:ℝ), r ≤ R ∧ ∃ δ > (0:ℝ), ∀ f : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 f (ball x R) →
      (∀ y ∈ ball x R, ∀ z ∈ ball x R,
        ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ K * dist z y ^ α) →
      (∀ y ∈ S ∩ ball x R, |f y| ≤ δ) →
      ∀ z ∈ ball x r, ‖fderiv ℝ f z‖ ≤ η := by
  have cont : Continuous (fun t : ℝ => K * (2*t)^α) :=
    continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr ha.le)
  have small : ∀ᶠ t : ℝ in 𝓝 0, K * (2*t)^α < η/2 :=
    cont.continuousAt.eventually (gt_mem_nhds (by
      simp only [mul_zero,Real.zero_rpow ha.ne']
      positivity : K * (2*(0:ℝ))^α < η/2))
  have interval : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0:ℝ) R := Ioo_mem_nhdsGT hR
  obtain ⟨r,⟨hr,lt⟩,tiny⟩ := (interval.and (small.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u,us,du⟩ := Metric.mem_closure_iff.mp atEdge r hr
  have uu : u ∈ S ∩ ball x r := ⟨us,mem_ball.mpr (by rwa [dist_comm])⟩
  obtain ⟨t,ht,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((op.inter isOpen_ball).mem_nhds uu)
  have subR : ball x r ⊆ ball x R := ball_subset_ball lt.le
  refine ⟨r,hr,lt.le,t*η/4,by positivity,?_⟩
  intro f reg osc size z hz
  have bound (p : SpatialPoint) (hp : p ∈ closedBall u t) :
      ‖fderiv ℝ f p - fderiv ℝ f z‖ ≤ η/2 := by
    have ds : dist p z ≤ 2*r := by
      have a := mem_ball.mp (sub hp).2
      have b := mem_ball.mp hz
      linarith only [dist_triangle_right p z x,a,b]
    exact (osc z (subR hz) p (subR (sub hp).2)).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg ds ha.le) hk).trans tiny.le)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm he.le
  intro v hv
  let y := u + t • v
  have sep : y-u = t • v := add_sub_cancel_left _ _
  have len : ‖y-u‖ = t := by rw [sep,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hv,mul_one]
  have hit : y ∈ closedBall u t := by rw [mem_closedBall,dist_eq_norm,len]
  have diff (p : SpatialPoint) (hp : p ∈ closedBall u t) : DifferentiableAt ℝ f p :=
    (reg.contDiffAt (isOpen_ball.mem_nhds (subR (sub hp).2))).differentiableAt one_ne_zero
  have error := (convex_closedBall u t).norm_image_sub_le_of_norm_fderiv_le' diff bound
    (mem_closedBall_self ht.le) hit
  have step : ‖fderiv ℝ f z (y-u)‖ ≤ t * η := by
    have e := norm_sub_le (f y) (f u)
    have eu := size u ⟨us,subR uu.2⟩
    have ey := size y ⟨(sub hit).1,subR (sub hit).2⟩
    rw [len] at error
    have tr := norm_sub_le (f y - f u) (f y - f u - fderiv ℝ f z (y-u))
    rw [sub_sub_cancel] at tr
    simp only [Real.norm_eq_abs] at e error tr ⊢
    linarith only [error,tr,e,eu,ey]
  rw [sep,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at step
  exact le_of_mul_le_mul_left step ht

end JSPPenrose
