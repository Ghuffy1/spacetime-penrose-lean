import JSPPenrose.RobinsonGreen

/-! Completion of the trace-free Hessian square in dimension three. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

open MetricContraction
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (T : V →L[ℝ] V →L[ℝ] ℝ) (v : V) (f : ℝ)

def rank : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ v).smulRight (innerSL ℝ v)
def gform : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ

open ContinuousLinearMap

omit [FiniteDimensional ℝ V] in
lemma rank_apply (x y : V) : rank v x y = ⟪x,v⟫ * ⟪y,v⟫ := by
  simp only [rank,ContinuousLinearMap.smulRight_apply,smul_apply,
    innerSL_apply_apply,smul_eq_mul]
  rw [real_inner_comm v x, real_inner_comm v y]

lemma trace_rank : MetricContraction.trace (rank v) = ‖v‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ V
  rw [trace_eq_sum _ b]
  simp only [rank_apply, ← sq]
  exact b.sum_sq_inner_right v

lemma rank_add : normSq (T + f • rank v) =
    normSq T + 2*f*T v v + f^2 * (‖v‖ ^ 2)^2 := by
  let b := stdOrthonormalBasis ℝ V
  have hx (i) : ∑ j, ⟪b j,v⟫ * T (b i) (b j) = T (b i) v := by
    calc
      _ = T (b i) (∑ j, ⟪b j,v⟫ • b j) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := by rw [b.sum_repr' v]
  have hy : ∑ i, ⟪b i,v⟫ * T (b i) v = T v v := by
    calc
      _ = T (∑ i, ⟪b i,v⟫ • b i) v := by
        simp only [map_sum, map_smul, sum_apply,
          smul_apply, smul_eq_mul]
      _ = _ := by rw [b.sum_repr' v]
  have he (i j) : ((T + f • rank v) (b i) (b j))^2 =
      (T (b i) (b j))^2 + (2*f*⟪b i,v⟫)*(⟪b j,v⟫ * T (b i) (b j)) +
      (f^2*⟪b i,v⟫^2)*⟪b j,v⟫^2 := by
    simp only [add_apply,smul_apply,smul_eq_mul,rank_apply]
    ring
  rw [normSq_eq_sum _ b, normSq_eq_sum T b]
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, hx, b.sum_sq_inner_right]
  simp_rw [mul_assoc (2*f), ← Finset.mul_sum, hy, ← Finset.sum_mul, ← Finset.mul_sum,
    b.sum_sq_inner_right]
  ring

lemma metric_sub (hd : Module.finrank ℝ V = 3) :
    normSq (T - f • gform) = normSq T - 2*f*MetricContraction.trace T + 3*f^2 := by
  classical
  let b := stdOrthonormalBasis ℝ V
  have he (i j) : ((T - f • (gform (V := V)) : V →L[ℝ] V →L[ℝ] ℝ) (b i) (b j))^2 =
      (T (b i) (b j))^2 + if i = j then (-2*f*T (b i) (b i) + f^2) else 0 := by
    simp only [sub_apply,smul_apply,smul_eq_mul]
    change (T (b i) (b j) - f * ⟪b i,b j⟫)^2 = _
    by_cases h : i = j
    · subst j
      simp only [ite_true, b.inner_eq_one]
      ring
    · simp only [h, ite_false, b.inner_eq_zero h]
      ring
  rw [normSq_eq_sum _ b, normSq_eq_sum T b, trace_eq_sum T b]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hd, nsmul_eq_mul, Nat.cast_ofNat]
  ring

def correction := T + (6*f) • rank v - (2*f*‖v‖^2) • gform

theorem corrected_square (hd : Module.finrank ℝ V = 3) (ht : MetricContraction.trace T = 0) :
    normSq (correction T v f) = normSq T + 12*f*T v v + 24*f^2*(‖v‖^2)^2 := by
  rw [correction,metric_sub _ _ hd,rank_add,trace_add,trace_smul,ht,trace_rank]
  ring

end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
