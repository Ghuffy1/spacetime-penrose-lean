import JSPPenrose.HorizonKruskal

/-! Kruskal metric coefficients, radius equation and radial derivative in lapse coordinates. -/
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

abbrev Space := (ℝ × ℝ) × SpatialPoint

def weight (l : ℝ) := horizonFactor (l^2) * l

def radial (l : ℝ) := 1 / (l * (1-l^2)^2)

def event (m l t : ℝ) (a : SpatialPoint) : Space :=
  ((-(weight l * Real.exp (-kappa m*t)),weight l * Real.exp (kappa m*t)),a)

def square (m N : ℝ) (v : Space) : ℝ :=
  -(16 * m^2 / horizonFactor N ^ 2) * v.1.1 * v.1.2 +
    radiusOfNorm m N ^ 2 * ‖v.2‖^2

lemma event_eq (hm : 0 < m) (hl : 0 < l) (hs : l^2 < 1) (t : ℝ) (a : SpatialPoint) :
    (kruskal m (radiusOfNorm m (l^2)) t,a) = event m l t a := by
  rw [kruskal_lapse_coordinates hm (sq_pos_of_pos hl) hs,Real.sqrt_sq hl.le]
  rfl

lemma factor_pos {n : ℝ} (hn : n < 1) : 0 < horizonFactor n :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (sub_pos.mpr hn))

lemma factor_square {n : ℝ} (hn : n < 1) :
    horizonFactor n ^ 2 = Real.exp (1/(1-n)) / (1-n) := by
  rw [horizonFactor,div_pow,Real.sq_sqrt (sub_pos.mpr hn).le,sq,← Real.exp_add]
  congr 2
  field_simp [(sub_pos.mpr hn).ne']
  ring

lemma radius_eq (m l t : ℝ) (a : SpatialPoint) :
    -(event m l t a).1.1 * (event m l t a).1.2 = horizonFactor (l^2)^2 * l^2 := by
  change -(-(weight l * _)) * (weight l * _) = _
  rw [neg_neg,mul_mul_mul_comm,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,mul_one,← sq]
  exact mul_pow _ _ _

lemma weight_smooth (hs : l^2 < 1) : ContDiffAt ℝ ∞ weight l := by
  have hp := sub_pos.mpr hs
  unfold weight horizonFactor
  fun_prop (disch := first | positivity | assumption)

theorem weight_deriv (hl : 0 < l) (hs : l^2 < 1) :
    HasDerivAt weight (weight l * radial l) l := by
  have hp := sub_pos.mpr hs
  have hq := Real.sqrt_pos.mpr hp
  have h0 : HasDerivAt (fun r : ℝ => 1-r^2) (-2*l) l := by
    convert ((hasDerivAt_id' l).pow 2).const_sub 1 using 1
    ring
  have hd := ((((hasDerivAt_const l (1:ℝ)).div (h0.const_mul 2) (by positivity)).exp).div
    (h0.sqrt hp.ne') hq.ne').mul (hasDerivAt_id' l)
  convert hd using 1
  · rfl
  unfold weight radial horizonFactor
  simp only [Pi.div_apply]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

lemma square_cont {m N : ℝ} (h : N < 1) (v : Space) :
    ContinuousAt (fun z : ℝ × Space => square m z.1 z.2) (N,v) := by
  have hp := sub_pos.mpr h
  unfold square horizonFactor radiusOfNorm
  fun_prop (disch := first | positivity | assumption)

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
