import JSPPenrose.AMOuterChartRadius

/-! Point selection with an extrinsic ball cutoff on the capillary graph. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

def gap (p : SpatialPoint) (R a : ℝ) (f : Field) (z : SpatialPoint) : ℝ :=
  margin p R z - (f z - a)^2

def restricted (p : SpatialPoint) (R a e : ℝ) (f : Field) : Field :=
  fun z => gap p R a f z ^ 2 * energy e f z

variable {p x z : SpatialPoint} {R a e : ℝ} {f : Field}

theorem gap_open (hf : Germ f x) (hh : 0 < gap p R a f x) :
    ∀ᶠ y in 𝓝 x, 0 < gap p R a f y := by
  have h : ContinuousAt (gap p R a f) x := by
    have hc : ContinuousAt (margin p R) x := by unfold margin; fun_prop
    exact hc.sub ((hf.smooth.continuousAt.sub continuousAt_const).pow 2)
  exact h.eventually (lt_mem_nhds hh)

theorem gap_inside (hR : 0 < R) (hh : 0 < gap p R a f x) :
    x ∈ ball p R ∧ |f x-a| < R := by
  unfold gap margin at hh
  rw [mem_ball,abs_lt]
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (f x-a),sq_nonneg (dist x p)]

theorem gap_peak (hR : 0 < R) (he : 0 < e)
    (hf : ∀ z ∈ closedBall p R, Germ f z)
    (hz : z ∈ ball p (R/2)) (hh : threshold R e < size f z) :
    ∃ x, 0 < gap p R (f z) f x ∧ IsLocalMax (restricted p R (f z) e f) x ∧
      1 < e^2 * gap p R (f z) f x ^ 2 * size f x := by
  let g := gap p R (f z) f
  let S := closedBall p R ∩ {x | 0 ≤ g x}
  have hcg : ContinuousOn g (closedBall p R) := by
    intro y hy
    have hc : ContinuousAt (margin p R) y := by unfold margin; fun_prop
    exact (hc.sub (((hf y hy).smooth.continuousAt.sub continuousAt_const).pow 2)).continuousWithinAt
  have hS : IsCompact S := (isCompact_closedBall p R).of_isClosed_subset
    (hcg.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
  have hco : ContinuousOn (restricted p R (f z) e f) S :=
    ((hcg.mono inter_subset_left).pow 2).mul (fun y hy =>
      (germ_energy (hf y hy.1) he).smooth.continuousAt.continuousWithinAt)
  have hz' : z ∈ closedBall p R := mem_closedBall.mpr (by linarith [mem_ball.mp hz])
  have hp : 0 < floorCoeff e := floor_pos e
  have hb : ceilCoeff e / e^2 < ((R^2/2)^2 * floorCoeff e) * size f z := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hh
  have hm : R^2/2 ≤ g z := by
    have h0 := dist_nonneg (x:=z) (y:=p)
    unfold g gap margin
    nlinarith [mem_ball.mp hz]
  have hzS : z ∈ S := ⟨hz',le_trans (by positivity) hm⟩
  have hl : ceilCoeff e / e^2 < restricted p R (f z) e f z := by
    unfold restricted
    rw [mul_assoc] at hb
    refine hb.trans_le (mul_le_mul ?_ (energy_bounds (hf z hz') he).1
      (mul_nonneg hp.le (size_nonneg_at (hf z hz'))) (sq_nonneg _))
    exact pow_le_pow_left₀ (by positivity) hm 2
  obtain ⟨x,hx,hmax⟩ := hS.exists_isMaxOn ⟨z,hzS⟩ hco
  have hb' := hl.trans_le (hmax hzS)
  have hk : ceilCoeff e / e^2 < g x^2 * (ceilCoeff e * size f x) :=
    hb'.trans_le (mul_le_mul_of_nonneg_left (energy_bounds (hf x hx.1) he).2 (sq_nonneg _))
  have hc := ceil_pos e
  have hbig : 1 < e^2 * g x ^ 2 * size f x := by
    apply (mul_lt_mul_iff_left₀ hc).mp
    linarith only [(div_lt_iff₀ (sq_pos_of_pos he)).mp hk]
  have hi : 0 < g x := by
    refine (show 0 ≤ g x from hx.2).lt_of_ne ?_
    intro h
    norm_num [← h] at hbig
  refine ⟨x,hi,hmax.isLocalMax ?_,hbig⟩
  filter_upwards [isOpen_ball.mem_nhds (gap_inside hR hi).1,gap_open (hf x hx.1) hi]
    with y hy hy' using ⟨ball_subset_closedBall hy,hy'.le⟩

theorem gap_scale (hf : Germ f x)
    (he : 0 < e) (hm : 0 < gap p R a f x) (hb : 1 < e^2 * gap p R a f x^2 * size f x) :
    ∃ r g, Aligned f x r (graphPlane (grad f x)) g ∧ intensity (graphPlane (grad f x)) g = 1 ∧
      r / gap p R a f x < e := by
  have hs : 0 < size f x := pos_of_mul_pos_right (lt_trans zero_lt_one hb) (by positivity)
  obtain ⟨g,hg⟩ := aligned_exists hf zero_lt_one
  have hz : 0 < localSize (graphPlane (grad f x)) g := by rw [← hg.size]; positivity
  obtain ⟨r,hr,hu⟩ := unit_scale ((sq_pos_of_pos hz).trans_le (intensity_bound _ _))
  have H := hg.scaled hr
  have hi := (hg.intensity hr).trans hu
  refine ⟨_,_,H,hi,(div_lt_iff₀ hm).mpr ?_⟩
  have hk := size_unit hi
  rw [← H.size] at hk
  have h1 : r^2 < (e * gap p R a f x)^2 := by
    apply (mul_lt_mul_iff_left₀ hs).mp
    linarith only [hk,hb]
  nlinarith only [h1,hr,mul_pos he hm]

end JSPPenrose.AMOuter.Curvature
