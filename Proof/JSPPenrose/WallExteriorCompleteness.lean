module

public import JSPPenrose.WallExteriorEnd
public import JSPPenrose.MetricComparison
public import JSPPenrose.RiemannianMapLipschitz
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
Completeness of the actual induced Riemannian distance on a closed
regular exterior follows from completeness of the ambient metric.
The ambient subspace distance and the induced length distance have
the same topology, and the former is bounded by the latter.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

theorem restrictedData_differential_norm (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0})
    (point : Retained function) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    letI : RiemannianBundle (SpatialTangent : Retained function → Type _) :=
      ⟨actual.metric.toRiemannianMetric⟩
    ∀ vector : SpatialTangent point,
      ‖mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point vector‖ = ‖vector‖ := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SpatialTangent : Retained function → Type _) :=
    ⟨actual.metric.toRiemannianMetric⟩
  change ∀ vector : SpatialTangent point,
    ‖mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point vector‖ = ‖vector‖
  intro vector
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  rfl

theorem restrictedData_inclusion_lipschitz (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    letI : EMetricSpace M := data.metricEMetricSpace
    letI : EMetricSpace (Retained function) := actual.metricEMetricSpace
    letI : PseudoEMetricSpace (Retained function) := actual.metricEMetricSpace.toPseudoEMetricSpace
    LipschitzWith 1 (Subtype.val : Retained function → M) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : RiemannianBundle (SpatialTangent : Retained function → Type _) :=
    ⟨actual.metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : Retained function → Type _) :=
    ⟨actual.metric.inner, actual.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : EMetricSpace M := data.metricEMetricSpace
  letI : EMetricSpace (Retained function) := actual.metricEMetricSpace
  letI : PseudoEMetricSpace (Retained function) := actual.metricEMetricSpace.toPseudoEMetricSpace
  letI : IsRiemannianManifold (𝓡∂ 3) M := ⟨fun _ _ => rfl⟩
  letI : IsRiemannianManifold (𝓡∂ 3) (Retained function) :=
    ⟨fun _ _ => rfl⟩
  change LipschitzWith 1 (Subtype.val : Retained function → M)
  apply RiemannianVolume.lipschitzWith_of_differential_bound
    ((inclusion_smooth function hsmooth hinterior hregular).of_le (by simp)) (by norm_num)
  intro point
  apply ContinuousLinearMap.opENorm_le_bound
  intro vector
  change ‖mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point vector‖ₑ ≤
    (1 : ℝ≥0∞) * ‖vector‖ₑ
  rw [eNorm_eq_iff_norm_eq.mpr
    (restrictedData_differential_norm function hsmooth hinterior hregular data hcompact point vector),
    one_mul]

theorem restrictedData_complete (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0}) (hcomplete : data.IsComplete) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    (restrictedData function hsmooth hinterior hregular data hcompact).IsComplete := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  let ambientMetric : EMetricSpace M := data.metricEMetricSpace
  let subspaceMetric : EMetricSpace (Retained function) :=
    EMetricSpace.induced Subtype.val Subtype.coe_injective ambientMetric
  let intrinsicMetric : EMetricSpace (Retained function) := actual.metricEMetricSpace
  have hsubspaceTopology : subspaceMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Retained function)) := rfl
  have hintrinsicTopology : intrinsicMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Retained function)) := actual.metricEMetricSpace_topology
  have hclosed : @IsClosed M ambientMetric.toUniformSpace.toTopologicalSpace
      {point : M | 0 ≤ function point} := isClosed_le continuous_const hsmooth.continuous
  have hsubspaceComplete : @CompleteSpace (Retained function) subspaceMetric.toUniformSpace := by
    letI : EMetricSpace M := ambientMetric
    letI : CompleteSpace M := hcomplete
    exact hclosed.isComplete.completeSpace_coe
  have hlipschitz := restrictedData_inclusion_lipschitz function hsmooth hinterior hregular data hcompact
  have hcomparison : ∀ source target : Retained function,
      subspaceMetric.edist source target ≤ ENNReal.ofReal 1 * intrinsicMetric.edist source target := by
    intro source target
    have hbound := hlipschitz source target
    change ambientMetric.edist source.val target.val ≤
      (1 : ℝ≥0∞) * intrinsicMetric.edist source target at hbound
    change ambientMetric.edist source.val target.val ≤
      ENNReal.ofReal 1 * intrinsicMetric.edist source target
    simpa only [ENNReal.ofReal_one] using hbound
  exact completeSpace_of_lipschitz_identity subspaceMetric intrinsicMetric
    (hsubspaceTopology.trans hintrinsicTopology.symm) 1 zero_lt_one hcomparison hsubspaceComplete

end

end JSPPenrose.WallExterior
