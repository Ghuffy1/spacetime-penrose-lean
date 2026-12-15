module

public import JSPPenrose.BoundaryGlobalExtension
public import JSPPenrose.ConnectionRiccati
public import JSPPenrose.ContractionRegularity

/-!
A smooth scalar conormal value has an actual compactly supported vector
extension on the original manifold, with support away from the outer face.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem vectorDivergence_smoothAt (data : SmoothInitialData M) {field : SpatialVectorField M}
    {point : M} (hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.vectorDivergence field) point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hp : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ _
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun first _ =>
    ContMDiffAt.sum (t := Finset.univ) fun second _ =>
      (data.frameInverseGram_smoothAt hframe trivialization.open_baseSet hp first second).mul
        (SmoothInitialData.tensorEvaluation_smoothAt (data.metric.contMDiff point)
          (data.connection_apply_smooth (hframe.contMDiffAt trivialization.open_baseSet hp first) hfield)
          (hframe.contMDiffAt trivialization.open_baseSet hp second))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [trivialization.open_baseSet.mem_nhds hp] with other hother
  change LinearMap.trace ℝ (SpatialTangent other) (data.connection field other).toLinearMap = _
  rw [MetricContraction.linearMap_trace_eq_inverse_gram (hframe.toBasisAt hother),
    data.gram_frameBasis hframe hother]
  simp only [IsLocalFrameOn.toBasisAt_coe]
  rfl

theorem exists_compact_conormal_extension (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) (domain : Set M) (hopen : IsOpen domain)
    (hboundary : (𝓡∂ 3).boundary M ⊆ domain)
    (boundaryValue : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ boundaryValue) :
    ∃ field : SpatialVectorField M,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun point => TotalSpace.mk' SpatialPoint point (field point)) ∧
      IsCompact (closure {point | field point ≠ 0}) ∧
      closure {point | field point ≠ 0} ⊆ domain ∧
      (∀ point ∉ domain, field =ᶠ[𝓝 point] (fun other => (0 : SpatialTangent other))) ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.vectorDivergence field) ∧
      ∀ point : BoundaryPoint M,
        data.metric.inner point.val (field point.val) (data.boundaryUnitNormal.value point) =
          boundaryValue point.val := by
  letI : SigmaCompactSpace M := endChart.sigmaCompactSpace
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨normal, hnormal, hnormalBoundary⟩ := data.exists_global_boundaryNormal_extension endChart
  obtain ⟨container, hcontainer, hinside, hsubset⟩ :=
    exists_compact_between data.compact_boundary hopen hboundary
  obtain ⟨cutoff, hone, hzero, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)) hinside (n := (⊤ : ℕ∞))
  let field : SpatialVectorField M := fun point => (cutoff point * boundaryValue point) • normal point
  have hfield : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint point (field point)) :=
    (cutoff.contMDiff.mul hsmooth).smul_section hnormal
  have hsupport : closure {point | field point ≠ 0} ⊆ container := by
    apply hcontainer.isClosed.closure_subset_iff.mpr
    intro point hpoint
    by_contra houtside
    exact hpoint (by simp only [field, hzero point houtside, zero_mul, zero_smul])
  refine ⟨field, hfield, hcontainer.of_isClosed_subset isClosed_closure hsupport,
    hsupport.trans hsubset, ?_, (fun point => data.vectorDivergence_smoothAt (hfield point)), ?_⟩
  · intro point hpoint
    have houtside : point ∉ closure {point | field point ≠ 0} :=
      fun hp => hpoint (hsubset (hsupport hp))
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds houtside] with other hother
    by_contra hnonzero
    exact hother (subset_closure hnonzero)
  · intro point
    have hcutoff : cutoff point.val = 1 := hone.self_of_nhdsSet point.val point.property
    have hunit : data.metric.inner point.val (data.boundaryUnitNormal.value point)
        (data.boundaryUnitNormal.value point) = 1 :=
      (data.boundaryUnitNormal.isUnitNormal point).1
    simp only [field, hcutoff, one_mul, hnormalBoundary, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hunit, mul_one]

end

end JSPPenrose.SmoothInitialData
