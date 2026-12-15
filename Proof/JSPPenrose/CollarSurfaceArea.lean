import JSPPenrose.CollarSurfaceImage
import JSPPenrose.CollarLocalBound
import JSPPenrose.CollarLocalMeasure
import JSPPenrose.SmoothSurfaceAreaBounds

/-! A local bound on the differential in the two metrics controls the full Hausdorff area of each transported surface. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N}
  {Ω D U : Set M} {F : M → N} {L : ℝ≥0}


attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable [T2Space M] [T2Space N]

theorem surface_measure_change
    (hs : ∀ p ∈ U, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) 1 F p)
    (hb : ∀ p ∈ U, ∀ v, base.tangentNorm (F p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) F p v) ≤
        (L : ℝ) * data.tangentNorm p v)
    (hD : IsCompact D) (hu : ∀ p ∈ D, U ∈ 𝓝 p) :
    base.surfaceAreaMeasure (F '' D) ≤ (L:ℝ≥0∞)^2 * data.surfaceAreaMeasure D := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : EMetricSpace M := data.metricEMetricSpace
  let : IsRiemannianManifold (𝓡∂ 3) M := ⟨fun _ _ => rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : RiemannianBundle (SpatialTangent : N → Type _) := ⟨base.metric.toRiemannianMetric⟩
  let : EMetricSpace N := base.metricEMetricSpace
  let : IsRiemannianManifold (𝓡∂ 3) N := ⟨fun _ _ => rfl⟩
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  apply local_area_image (L:=L) (f:=F) hD
  intro x hx
  refine local_lipschitz_change (I:=𝓡∂ 3) (J:=𝓡∂ 3) (hu _ hx) hs ?_
  intro p hp
  have hnorm : ‖mfderiv (𝓡∂ 3) (𝓡∂ 3) F p‖ ≤ (L : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ L.property
    intro v
    rw [← base.tangentNorm_eq_bundle_norm (F p), ← data.tangentNorm_eq_bundle_norm p]
    exact hb p hp v
  simp only [eNorm, nnNorm]
  exact_mod_cast hnorm

theorem surface_real_change {S : SmoothClosedSurface M} {T : SmoothClosedSurface N}
    (he : T.carrier = F '' S.carrier)
    (hs : ∀ p ∈ U, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) 1 F p)
    (hb : ∀ p ∈ U, ∀ v, base.tangentNorm (F p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) F p v) ≤
        (L : ℝ) * data.tangentNorm p v) (hu : ∀ p ∈ S.carrier, U ∈ 𝓝 p) :
    T.realArea base ≤ (L:ℝ)^2 * S.realArea data := by
  have ha : T.area base ≤ (L:ℝ≥0∞)^2 * S.area data := by
    unfold SmoothClosedSurface.area
    rw [he]
    exact surface_measure_change hs hb S.isCompact hu
  have hfinite := (S.area_lt_top data).ne
  have hr : (L:ℝ≥0∞)^2 * S.area data ≠ ⊤ := by finiteness
  simpa only [SmoothClosedSurface.realArea, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal] using ENNReal.toReal_mono hr ha

end JSPPenrose.FixedProfileJet.ExhaustionData
