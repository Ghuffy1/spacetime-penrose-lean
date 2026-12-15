import JSPPenrose.TraceSlackTranslation
import JSPPenrose.ConstantTraceConstraints
import JSPPenrose.PhysicalWarpedData

/-! Pointwise unit-vector control of the momentum norm and exact vanishing for time-symmetric data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}


open FiberBundle RestCorrection
variable {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ψ)
set_option maxHeartbeats 450000


theorem zero_tensor_id (hz : ∀ p, data.secondFundamentalForm p = 0) :
    data.affineSecondFundamental 0 0 = data := by
  refine data_ext_fields ?_ ?_
  · rfl
  intro p v w
  simp only [data.affineSecondFundamental_apply, hz p, zero_apply,
    zero_mul, add_zero]

theorem zero_tensor_trace (hz : ∀ p, data.secondFundamentalForm p = 0) (p : M) :
    traceValue data p = 0 := by
  have he := data.affineSecondFundamental_trace 0 0 p
  rw [zero_tensor_id hz,zero_mul,mul_zero,add_zero] at he
  exact he

theorem zero_tensor_momentum (hz : ∀ p, data.secondFundamentalForm p = 0) (p : M) :
    data.momentumCovector p = 0 := by
  have he := data.affineSecondFundamental_momentum 0 0 p
  rw [zero_tensor_id hz,zero_smul] at he
  exact he

theorem momentum_unit_cost {m : ℝ} (hm : 0 ≤ m)
    (hc : ∀ v : SpatialTangent p, data.metric.inner p v v = 1 →
        |data.momentumCovector p v| ≤ m/4) :
    Real.sqrt (data.intrinsicMomentumNormSq p) ≤ m/2 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let B := stdOrthonormalBasis ℝ (SpatialTangent p)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [data.intrinsicMomentumNormSq_eq_sum p B]
  refine (Finset.sum_le_sum (g:=fun _ => (m/4)^2) ?_).trans ?_
  · intro i _
    have he : data.metric.inner p (B i) (B i) = 1 := by
      change ⟪B i,B i⟫ = 1
      rw [real_inner_self_eq_norm_sq,B.orthonormal.norm_eq_one,one_pow]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc _ he) 2
  · have hd : Module.finrank ℝ (SpatialTangent p) = 3 := by
      change Module.finrank ℝ SpatialPoint = 3
      simp [SpatialPoint]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hd,nsmul_eq_mul]
    norm_num
    nlinarith [sq_nonneg m]

end JSPPenrose.FixedProfileJet.ExhaustionData
