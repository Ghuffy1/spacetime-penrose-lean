import SourcedFields
import FaceDensity

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle FiberBundle Filter Manifold Set
open scoped ContDiff Manifold Topology
namespace JSPPenrose.OriginalHalfPatch
open CoupledWarp IntrinsicFixedProfileSecondMap

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

private theorem raise_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    MetricContraction.raiseIndex (0 : V →L[ℝ] V →L[ℝ] ℝ) = 0 := by
  ext v
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [MetricContraction.raiseIndex_inner]
  rfl

omit [T2Space M] in
theorem tensorDrift_zero (data : SmoothInitialData M) (z f : M → ℝ) (scale : ℝ)
    (hs : 0 < scale) (p : M) (hK : data.secondFundamentalForm p = 0) :
    tensorDrift data z f scale hs p = 0 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  simp [tensorDrift, hK, raise_zero]

theorem weightedDrift_zero (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (z f : M → ℝ) (scale : ℝ) (hs : 0 < scale) (s : ℝ) (x : SpatialPoint)
    (hK : data.secondFundamentalForm (patch.coordinates.parametrization x) = 0) :
    patch.weightedDrift data (vectorLoad data z f scale hs s) x = 0 := by
  ext i
  simp [ConormalBoundaryPatch.weightedDrift, vectorLoad, tensorDrift_zero _ _ _ _ _ _ hK]

theorem weightedBoundaryLoad_negative_at_nonpositive_height
    (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (z f : M → ℝ) (scale : ℝ) (hs : 0 < scale) (s : ℝ) (hs4 : s < 4)
    (N : M → ℝ) (sw : ℝ → ℝ) (hsw : ∀ t ≤ 0, sw t = 0)
    (hg : patch.regularityMetric data patch.base = 1)
    (hK : data.secondFundamentalForm patch.center.val = 0)
    (hmean : data.boundaryUnitNormal.meanCurvature patch.center = 0)
    (htrace : traceValue data z f scale hs patch.center.val = 0)
    (hN : 0 < N patch.center.val) (hh : height data z f scale hs patch.center.val ≤ 0) :
    patch.weightedBoundaryLoad data (boundaryLoadExtension data z f scale hs s N sw) patch.base < 0 := by
  let p := patch.center.val
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have htang : data.boundarySurface.embedded.tangentialTrace data patch.center
      (data.boundaryUnitNormal.value patch.center) = 0 := by
    rw [EmbeddedSurface.tangentialTrace_eq]
    change data.intrinsicTrace data.secondFundamentalForm p -
      data.secondFundamentalForm p _ _ = 0
    dsimp only [SmoothInitialData.intrinsicTrace, p]
    simp [hK, MetricContraction.trace, raise_zero]
    rfl
  have hden : 0 < denominator data z f scale hs patch.center.val := by
    have hq : 0 ≤ slopeNormSq data f patch.center.val := data.metric_nonneg _ _
    unfold denominator
    positivity
  have hw : 0 < conformalWeight data z f scale hs patch.center.val :=
    mul_pos (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)) (Real.sqrt_pos.mpr hden)
  rw [patch.weightedBoundaryLoad_base_of_normalized data _ hg]
  simp [boundaryLoadExtension, patch.center.property, boundaryLoad,
    hsw _ hh, hmean, htrace, htang, tensorDrift_zero _ _ _ _ _ _ hK]
  have hpos : 0 < min (1 : ℝ) (4 - s) := lt_min (by norm_num) (sub_pos.mpr hs4)
  exact mul_pos (mul_pos hpos hw) (mul_pos hN (inv_pos.mpr hden))

end JSPPenrose.OriginalHalfPatch
