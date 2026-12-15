import JSPPenrose.TimeExpansionJet

/-! On a normalized seam the tensor contribution to the expansion depends only on the normal entry of trace-reversed momentum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Matrix AsymptoticEnd EllipticPdes.Sobolev CompactFlatHessian
open CollarCoordinates CollarConstraint Exterior
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {G K : TensorField} {y : SpatialPoint} {s : ℝ}
variable {g P : CovariantTensor} {A B : SpatialIndex → CovariantTensor}

theorem time_projected_trace (K : CovariantTensor) (hg : g.PosDef)
    (hn : ∀ i, g 0 i = if i = 0 then 1 else 0) :
    tensorTrace (tangentMatrix g⁻¹ timeAxis 0) K =
      fullTensorTrace g K - K 0 0 := by
  rw [projected_trace K hg.inv,time_square_one hg hn,time_axis_normalized hg hn]
  simp [timeAxis,Pi.single_apply,ite_mul,fullTensorTrace,tensorTrace]

theorem time_momentum_normal (P : CovariantTensor) (hg : g.PosDef)
    (hn : ∀ i, g 0 i = if i = 0 then 1 else 0) :
    tensorTrace (tangentMatrix g⁻¹ timeAxis 0) (fullReconstructedTensor g P) =
      -P 0 0 := by
  rw [time_projected_trace _ hg hn]
  have hsymm : g.IsSymm := by
    ext i j
    simpa using hg.isHermitian.apply i j
  have h := congrArg (fun A : CovariantTensor => A 0 0)
    (fullReconstructedTensor_traceReversal g P hsymm hg.det_pos.ne')
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hn,ite_true,mul_one] at h
  linarith only [h]

theorem timeExpansion_normal (s : ℝ) (P : CovariantTensor) (hg : g.PosDef)
    (hn : ∀ i, g 0 i = if i = 0 then 1 else 0) :
    timeExpansion s g A P =
      -s * P 0 0 + tensorTrace (tangentMatrix g⁻¹ timeAxis 0) (timeHessian g A) := by
  rw [timeExpansion,tangentialValue,trace_sign,time_momentum_normal _ hg hn,
    time_square_one hg hn,add_zero,Real.sqrt_one,inv_one,one_mul]
  ring

theorem timeHessian_mix (g : CovariantTensor) (A B : SpatialIndex → CovariantTensor) (a : ℝ) :
    timeHessian g (fun i => (1-a) • A i + a • B i) =
      (1-a) • timeHessian g A + a • timeHessian g B := by
  ext i j
  simp only [timeHessian,Matrix.of_apply,metricChristoffelJet,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  simp only [div_eq_mul_inv,Finset.sum_mul,← Finset.sum_neg_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem timeExpansion_mix (s : ℝ) (P Q : CovariantTensor) (hg : g.PosDef)
    (hn : ∀ i, g 0 i = if i = 0 then 1 else 0)
    (hm : P 0 0 = Q 0 0) (A B : SpatialIndex → CovariantTensor) (a b : ℝ) :
    timeExpansion s g (fun i => (1-a) • A i + a • B i) (P + b • (Q-P)) =
      (1-a) * timeExpansion s g A P + a * timeExpansion s g B Q := by
  rw [timeExpansion_normal _ _ hg hn,timeExpansion_normal _ _ hg hn,
    timeExpansion_normal _ _ hg hn,timeHessian_mix]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,smul_eq_mul,hm,sub_self,
    mul_zero,add_zero]
  let U := tangentMatrix g⁻¹ timeAxis 0
  have htr (E F : CovariantTensor) :
      tensorTrace U ((1-a) • E + a • F) =
        (1-a)*tensorTrace U E + a*tensorTrace U F := by
    unfold tensorTrace
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [htr]
  ring

end JSPPenrose.FixedProfileJet.ExhaustionData
