import JSPPenrose.AMOuterEnergySmooth
import JSPPenrose.AMOuterCompactJet

/-! A quantitative point selection on a Cartesian ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

open Metric

def margin (p : SpatialPoint) (R : ℝ) (z : SpatialPoint) : ℝ := R^2 - dist z p ^ 2

def localized (p : SpatialPoint) (R e : ℝ) (f : Field) : Field :=
  fun z => margin p R z ^ 2 * energy e f z

def threshold (R e : ℝ) : ℝ :=
  (ceilCoeff e / e^2) / ((R^2/2)^2 * floorCoeff e)

theorem margin_expand (p z : SpatialPoint) (R : ℝ) :
    margin p R z = R^2 - ∑ i, (z i - p i)^2 := by
  simp only [margin,dist_eq_norm,EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]

theorem margin_pos {p z : SpatialPoint} {R : ℝ} (hz : z ∈ ball p R) :
    0 < margin p R z := by
  have h := mem_ball.mp hz
  exact sub_pos.mpr (sq_lt_sq' (by linarith [dist_nonneg (x:=z) (y:=p)]) h)

theorem localized_cont {p : SpatialPoint} {R e : ℝ} (he : 0 < e) {f : Field}
    (hf : ∀ z ∈ closedBall p R, Germ f z) :
    ContinuousOn (localized p R e f) (closedBall p R) := by
  intro z hz
  have hc : ContinuousAt (fun z => margin p R z ^ 2) z := by unfold margin; fun_prop
  exact (hc.mul (germ_energy (hf z hz) he).smooth.continuousAt).continuousWithinAt

theorem select_point {p : SpatialPoint} {R e : ℝ} (hR : 0 < R) (he : 0 < e) {f : Field}
    (hf : ∀ z ∈ closedBall p R, Germ f z)
    {z : SpatialPoint} (hz : z ∈ ball p (R/2)) (hh : threshold R e < size f z) :
    ∃ x ∈ ball p R, IsLocalMax (localized p R e f) x ∧
      1 < e^2 * margin p R x ^ 2 * size f x := by
  have hz' : z ∈ closedBall p R := mem_closedBall.mpr (by linarith [mem_ball.mp hz])
  have hp : 0 < floorCoeff e := floor_pos e
  have hb : ceilCoeff e / e^2 < ((R^2/2)^2 * floorCoeff e) * size f z := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hh
  have hm : R^2/2 ≤ margin p R z := by
    have h0 := dist_nonneg (x:=z) (y:=p)
    unfold margin
    nlinarith [mem_ball.mp hz]
  have hl : ceilCoeff e / e^2 < localized p R e f z := by
    unfold localized
    rw [mul_assoc] at hb
    refine hb.trans_le (mul_le_mul ?_ (energy_bounds (hf z hz') he).1
      (mul_nonneg hp.le (size_nonneg_at (hf z hz'))) (sq_nonneg _))
    exact pow_le_pow_left₀ (by positivity) hm 2
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall p R).exists_isMaxOn ⟨z,hz'⟩ (localized_cont he hf)
  have hb' := hl.trans_le (hmax hz')
  have hk : ceilCoeff e / e^2 < margin p R x^2 * (ceilCoeff e * size f x) :=
    hb'.trans_le (mul_le_mul_of_nonneg_left (energy_bounds (hf x hx) he).2 (sq_nonneg _))
  have hc := ceil_pos e
  have hbig : 1 < e^2 * margin p R x ^ 2 * size f x := by
    apply (mul_lt_mul_iff_left₀ hc).mp
    linarith only [(div_lt_iff₀ (sq_pos_of_pos he)).mp hk]
  have hi : x ∈ ball p R := by
    apply mem_ball.mpr
    refine (mem_closedBall.mp hx).lt_of_ne ?_
    intro h
    norm_num [margin,h] at hbig
  exact ⟨x,hi,hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall),
    hbig⟩

theorem point_scale {p x : SpatialPoint} {R e : ℝ} {f : Field} (hf : Germ f x)
    (he : 0 < e) (hx : x ∈ ball p R) (hb : 1 < e^2 * margin p R x^2 * size f x) :
    ∃ r g, Aligned f x r (graphPlane (grad f x)) g ∧ intensity (graphPlane (grad f x)) g = 1 ∧
      r / margin p R x < e := by
  have hm := margin_pos hx
  have hs : 0 < size f x := pos_of_mul_pos_right (lt_trans zero_lt_one hb) (by positivity)
  obtain ⟨g,hg⟩ := aligned_exists hf zero_lt_one
  have hz : 0 < localSize (graphPlane (grad f x)) g := by rw [← hg.size]; positivity
  obtain ⟨r,hr,hu⟩ := unit_scale ((sq_pos_of_pos hz).trans_le (intensity_bound _ _))
  have H := hg.scaled hr
  have hi := (hg.intensity hr).trans hu
  refine ⟨_,_,H,hi,(div_lt_iff₀ hm).mpr ?_⟩
  have hk := size_unit hi
  rw [← H.size] at hk
  have h1 : r^2 < (e * margin p R x)^2 := by
    apply (mul_lt_mul_iff_left₀ hs).mp
    linarith only [hk,hb]
  nlinarith only [h1,hr,mul_pos he hm]

end JSPPenrose.AMOuter.Curvature
