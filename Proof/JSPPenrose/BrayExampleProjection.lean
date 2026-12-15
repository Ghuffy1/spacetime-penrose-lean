import JSPPenrose.BrayExampleDirection
import JSPPenrose.RiemannianMapLipschitz

/-! The Schwarzschild areal radius r (1 + 1/r)² is at least four.
Consequently the projection to the Euclidean unit sphere is globally
1/4-Lipschitz for the extended distance, including on extra components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X)

theorem shadow_smooth : ContMDiff I₃ 𝓘(ℝ,V) ∞ B.shadow :=
  fun p => (smooth_direction (norm_pos_iff.mp (B.pos p))).contMDiffAt.comp p (B.regular p)

theorem areal_radius_lower (p : X) : 4 ≤ B.u p ^ 2 * ‖B.x p‖ := by
  have h := B.pos p
  unfold u
  field_simp
  nlinarith only [sq_nonneg (‖B.x p‖ - 1)]

theorem shadow_bound (p : X) (v : SpatialTangent p) :
    ‖δ B.shadow p v‖ ≤ (4:ℝ)⁻¹ * B.d.tangentNorm p v := by
  by_cases hp : p ∈ B.C
  · have he : δ B.shadow p v = fderiv ℝ direction (B.x p) (δ B.x p v) := by
      rw [show B.shadow = direction ∘ B.x from rfl,
        mvfderiv_comp_apply p
          ((smooth_direction (norm_pos_iff.mp (B.pos p))).contMDiffAt.mdifferentiableAt (by simp))
          ((B.regular p).mdifferentiableAt (by simp)), mvfderiv_eq_fderiv]
      rfl
    rw [he,d,SmoothInitialData.conformal_tangentNorm,SmoothInitialData.tangentNorm,
      B.inner p hp,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),
      ← div_eq_inv_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 4), mul_comm]
    calc
      _ ≤ (B.u p ^ 2 * ‖B.x p‖) * ‖fderiv ℝ direction (B.x p) (δ B.x p v)‖ :=
        mul_le_mul_of_nonneg_right (B.areal_radius_lower p) (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (direction_bound (norm_pos_iff.mp (B.pos p)) _) (sq_nonneg _)
  obtain ⟨a,_,ha⟩ := B.other
  have h : B.shadow =ᶠ[𝓝 p] fun _ => direction a := by
    filter_upwards [B.clopen.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact congrArg direction (ha q hq)
  simp only [mvfderiv,h.mfderiv_eq,mfderiv_const,ContinuousLinearMap.comp_apply,
    _root_.zero_apply,map_zero,norm_zero]
  exact mul_nonneg (by norm_num) (B.d.tangentNorm_nonneg _ _)

theorem shadow_lipschitz [T2Space X] :
    letI := B.d.metricEMetricSpace
    LipschitzWith ((4:ℝ≥0)⁻¹) B.shadow := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨B.d.metric.toRiemannianMetric⟩
  let : EMetricSpace X := B.d.metricEMetricSpace
  let : IsRiemannianManifold (𝓡∂ 3) X := ⟨fun _ _ => rfl⟩
  apply RiemannianVolume.lipschitzWith_of_differential_bound
    (B.shadow_smooth.of_le (by simp)) (by positivity)
  intro p
  rw [← ofReal_norm,← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [norm_tangentSpace_vectorSpace,NNReal.coe_inv,NNReal.coe_ofNat]
  have h := B.shadow_bound p v
  rw [B.d.tangentNorm_eq_bundle_norm] at h
  exact h

end Base

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
