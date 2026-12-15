import JSPPenrose.GapStepData

/-! The inverse metric jump is bounded after division by the first power of the cutoff. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


theorem metric_jump {N : ℝ≥0} (hp : ∀ z ∈ A, (g z).PosDef)
    (hg : LipschitzOnWith N (fun z => (g z)⁻¹) A)
    (hx : x ∈ A) (hy : y ∈ A) (ht : 0 < t) (hd : dist y x ≤ t*L) :
    ∃ T : CovariantTensor, ‖T‖ ≤ N*L ∧ Tᵀ = T ∧ (g y)⁻¹ = (g x)⁻¹ + t • T := by
  refine ⟨t⁻¹ • ((g y)⁻¹ - (g x)⁻¹),?_,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos ht,inv_mul_le_iff₀ ht,← dist_eq_norm]
    exact (hg.dist_le_mul y hy x hx).trans
      ((mul_le_mul_of_nonneg_left hd N.property).trans_eq (mul_left_comm (N:ℝ) t L))
  · rw [transpose_smul,transpose_sub,symmetric_real (hp y hy).inv,symmetric_real (hp x hx).inv]
  rw [smul_inv_smul₀ ht.ne',add_sub_cancel]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
theorem compact_metric_step {c : SmoothCoordinateChart M} {data : SmoothInitialData M}
    (hc : IsCompact A) (hv : Convex ℝ A) (ho : A ⊆ c.chart.target) :
    ∃ N : ℝ≥0, LipschitzOnWith N (fun z => (c.metricInCoordinates data z)⁻¹) A := by
  have hh : ContDiffOn ℝ 1 (fun z => (c.metricInCoordinates data z)⁻¹) A :=
    fun z hz => ((contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (ho hz))
      (c.metricInCoordinates_posDef data (ho hz)).det_pos.ne').of_le (by simp)).contDiffWithinAt
  exact hh.exists_lipschitzOnWith one_ne_zero hv hc

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
