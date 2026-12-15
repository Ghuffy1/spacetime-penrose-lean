import JSPPenrose.SchwarzExampleBase
import JSPPenrose.RiemannianMapLipschitz
import JSPPenrose.ConformalCompleteness

/-! Completeness by pulling compact Euclidean balls back under the spatial projection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}


set_option synthInstance.maxHeartbeats 120000

theorem dx_norm (p : X) (v : SpatialTangent p) :
    ‖δ B.x p v‖ ≤ B.flat.tangentNorm p v := by
  by_cases hp : p ∈ B.C
  · rw [SmoothInitialData.tangentNorm,B.inner p hp,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨a,_,ha⟩ := B.other
  have h : B.x =ᶠ[𝓝 p] fun _ => a := by
    filter_upwards [B.clopen.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact ha q hq
  simp only [mvfderiv,h.mfderiv_eq,mfderiv_const,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply,map_zero,norm_zero]
  exact B.flat.tangentNorm_nonneg _ _

theorem x_lipschitz : letI := B.flat.metricEMetricSpace; LipschitzWith 1 B.x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨B.flat.metric.toRiemannianMetric⟩
  let : EMetricSpace X := B.flat.metricEMetricSpace
  let : IsRiemannianManifold (𝓡∂ 3) X := ⟨fun _ _ => rfl⟩
  apply RiemannianVolume.lipschitzWith_of_differential_bound
    (B.regular.of_le (by simp)) one_pos
  intro p
  rw [← ofReal_norm,← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  apply ContinuousLinearMap.opNorm_le_bound _ (by simp)
  intro v
  rw [norm_tangentSpace_vectorSpace,NNReal.coe_one,one_mul]
  have h := B.dx_norm p v
  rw [B.flat.tangentNorm_eq_bundle_norm] at h
  exact h

theorem flatComplete : B.flat.IsComplete := by
  let : EMetricSpace X := B.flat.metricEMetricSpace
  constructor
  intro F hf
  obtain ⟨S,hS,hdiam⟩ := (EMetric.cauchy_iff.mp hf).2 1 one_pos
  have : F.NeBot := hf.1
  obtain ⟨p,hp⟩ := Filter.nonempty_of_mem (f:=F) (by exact hS)
  have hcap := B.proper.isCompact_preimage (isCompact_closedBall (B.x p) 1)
  have hsub : S ⊆ B.x ⁻¹' closedBall (B.x p) 1 := by
    intro y hy
    have he := B.x_lipschitz y p
    rw [ENNReal.coe_one,one_mul] at he
    have hv := he.trans (hdiam y hy p hp).le
    rw [edist_dist,← ENNReal.ofReal_one] at hv
    exact mem_closedBall.mpr ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hv)
  obtain ⟨z,_,h⟩ := hcap.isComplete F hf (le_principal_iff.mpr (mem_of_superset hS hsub))
  exact ⟨z,h⟩

theorem complete : B.d.IsComplete :=
  B.flat.isComplete_conformal_of_lowerBound B.u B.smooth B.u_pos 1 one_pos
    (fun p => le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg _))) B.flatComplete

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
