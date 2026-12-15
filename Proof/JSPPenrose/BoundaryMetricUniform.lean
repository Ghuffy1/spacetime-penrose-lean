module

public import JSPPenrose.BoundaryMetricDeformation

/-!
Compact support upgrades the local metric differential estimate to a uniform
bound on the whole manifold and hence to a global Lipschitz estimate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped Topology ContDiff Manifold NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem eventually_push_differential_norm_le_on_compact (data : SmoothInitialData M)
    (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M)
    {compactSet : Set M} (hcompact : IsCompact compactSet) {factor : ℝ} (hfactor : 1 < factor) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ∀ᶠ parameter in 𝓝[Ico (0 : ℝ) (BoundaryPushFamily.radius pushes points)] 0,
      ∀ point ∈ compactSet,
        ‖mfderiv (𝓡∂ 3) (𝓡∂ 3) (BoundaryPushFamily.compose pushes points parameter) point‖ ≤
          factor ^ 3 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hlocal : ∀ point ∈ compactSet,
      {pair : ℝ × M | ‖mfderiv (𝓡∂ 3) (𝓡∂ 3)
        (BoundaryPushFamily.compose pushes points pair.1) pair.2‖ ≤ factor ^ 3} ∈
        (𝓝[Ico (0 : ℝ) (BoundaryPushFamily.radius pushes points)] 0) ×ˢ 𝓝 point := by
    intro point _
    simpa +instances only [Filter.Eventually, nhdsWithin_prod_eq, nhdsWithin_univ] using
      data.eventually_push_differential_norm_le pushes points point hfactor
  have huniform : ∀ᶠ pair : ℝ × M in
      (𝓝[Ico (0 : ℝ) (BoundaryPushFamily.radius pushes points)] 0) ×ˢ 𝓝ˢ compactSet,
      ‖mfderiv (𝓡∂ 3) (𝓡∂ 3)
        (BoundaryPushFamily.compose pushes points pair.1) pair.2‖ ≤ factor ^ 3 :=
    hcompact.mem_prod_nhdsSet_of_forall hlocal
  exact huniform.curry.mono fun _ h => h.self_of_nhdsSet

theorem eventually_push_differential_norm_le_global (data : SmoothInitialData M)
    (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M)
    {factor : ℝ} (hfactor : 1 < factor) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ∀ᶠ parameter in 𝓝[Ico (0 : ℝ) (BoundaryPushFamily.radius pushes points)] 0,
      ∀ point,
        ‖mfderiv (𝓡∂ 3) (𝓡∂ 3) (BoundaryPushFamily.compose pushes points parameter) point‖ ≤
          factor ^ 3 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hlocal := data.eventually_push_differential_norm_le_on_compact pushes points
    (BoundaryPushFamily.motionSet_compact pushes points) hfactor
  filter_upwards [hlocal] with parameter hparameter
  intro point
  by_cases hpoint : point ∈ BoundaryPushFamily.motionSet pushes points
  · exact hparameter point hpoint
  · have hequal : BoundaryPushFamily.compose pushes points parameter =ᶠ[𝓝 point] id := by
      filter_upwards [(BoundaryPushFamily.motionSet_compact pushes points).isClosed.isOpen_compl.mem_nhds
        hpoint] with other hother
      exact BoundaryPushFamily.compose_eq_self_off pushes points parameter hother
    have hfixed : BoundaryPushFamily.compose pushes points parameter point = point :=
      hequal.self_of_nhds
    rw [hequal.mfderiv_eq, mfderiv_id, hfixed]
    change ‖ContinuousLinearMap.id ℝ (SpatialTangent point)‖ ≤ factor ^ 3
    exact ContinuousLinearMap.norm_id_le.trans (one_le_pow₀ hfactor.le)

theorem eventually_push_lipschitz (data : SmoothInitialData M)
    (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M)
    {factor : ℝ} (hfactor : 1 < factor) :
    letI : EMetricSpace M := data.metricEMetricSpace
    ∀ᶠ parameter in 𝓝[Ico (0 : ℝ) (BoundaryPushFamily.radius pushes points)] 0,
      LipschitzWith (⟨factor ^ 3, by positivity⟩ : ℝ≥0)
        (BoundaryPushFamily.compose pushes points parameter) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : EMetricSpace M := data.metricEMetricSpace
  let constant : ℝ≥0 := ⟨factor ^ 3, by positivity⟩
  have hpositive : 0 < constant := by
    change 0 < factor ^ 3
    positivity
  filter_upwards [data.eventually_push_differential_norm_le_global pushes points hfactor,
    self_mem_nhdsWithin] with parameter hnorm hparameter
  apply data.map_lipschitz_of_differential_bound
    (BoundaryPushFamily.compose pushes points parameter)
    (BoundaryPushFamily.compose_contMDiff pushes points hparameter.1 hparameter.2) hpositive
  intro point vector
  rw [data.tangentNorm_eq_bundle_norm, data.tangentNorm_eq_bundle_norm]
  exact ((mfderiv (𝓡∂ 3) (𝓡∂ 3) (BoundaryPushFamily.compose pushes points parameter) point).le_opNorm
    vector).trans (mul_le_mul_of_nonneg_right (hnorm point) (norm_nonneg vector))

end

end JSPPenrose.SmoothInitialData
