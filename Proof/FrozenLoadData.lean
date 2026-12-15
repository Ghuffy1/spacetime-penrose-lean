import FrozenWithinSource

/-! The continuous signed loads from the closed profile jets. -/
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open ManifoldMixedGraph
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance closedProfileLoadMeasurableSpace : MeasurableSpace M := borel M
local instance closedProfileLoadBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem bounded_indicator_memLp (data : SmoothInitialData M) {domain : Set M}
    (hopen : IsOpen domain) (hcompact : IsCompact (closure domain))
    (value : M → ℝ) (hcontinuous : ContinuousOn value domain)
    (bound : ℝ) (hbound : ∀ point ∈ domain, |value point| ≤ bound) :
    MemLp (domain.indicator value) 2 data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  let : IsFiniteMeasure (data.volume.restrict domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hcompact.measure_lt_top⟩
  have hmem : MemLp value 2 (data.volume.restrict domain) :=
    MemLp.of_bound (hcontinuous.aestronglyMeasurable hopen.measurableSet) bound
      ((ae_restrict_mem hopen.measurableSet).mono fun point hp => by
        simpa only [Real.norm_eq_abs] using hbound point hp)
  exact (memLp_indicator_iff_restrict hopen.measurableSet.nullMeasurableSet).mpr hmem

def closedInputMixedLoad (data : SmoothInitialData M)
    (region : Set M) (hcompact : IsCompact region)
    (hunique : UniqueMDiffOn (𝓡∂ 3) region)
    (hregular : closure (interior region) = region)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (homotopy delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : M → ℝ) (penalty : ℝ → ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region)
    (hsource : ContinuousOn sourceWeight region) (hzero : ContinuousOn penaltyZero region)
    (hone : ContinuousOn penaltyOne region) (hpenalty : Continuous penalty) :
    ContinuousIntrinsicMixedLoad data (interior region) := by
  let bulk := scalarLoad data prescribed function scale hscale homotopy delta capillarity epsilon
    penaltySize sourceWeight penaltyZero penaltyOne penalty
  let drift := vectorLoad data prescribed function scale hscale homotopy
  have hclosure : IsCompact (closure (interior region)) := hregular.symm ▸ hcompact
  have hf (point : M) (hp : point ∈ interior region) :=
    (hfunction point (interior_subset hp)).contMDiffAt (mem_interior_iff_mem_nhds.mp hp)
  have hZ (point : M) (hp : point ∈ interior region) :=
    (hprescribed point (interior_subset hp)).contMDiffAt (mem_interior_iff_mem_nhds.mp hp)
  have hbulk : MemLp ((interior region).indicator fun point => -bulk point) 2 data.volume := by
    obtain ⟨bulkBound, _hbulkNonnegative, hbulkBound⟩ :=
      IntrinsicFixedProfileWithin.exists_scalarLoad_bound_on_interior data region hcompact hunique
        prescribed function scale hscale homotopy delta capillarity epsilon penaltySize
        sourceWeight penaltyZero penaltyOne penalty hprescribed hfunction hsource hzero hone hpenalty
    exact bounded_indicator_memLp data isOpen_interior hclosure _
      (fun point hp => (scalarLoad_continuousAt_two data prescribed function scale hscale
        homotopy delta capillarity epsilon penaltySize sourceWeight penaltyZero penaltyOne penalty
        (hZ point hp) (hf point hp) ((hsource point (interior_subset hp)).continuousAt
          (mem_interior_iff_mem_nhds.mp hp)) ((hzero point (interior_subset hp)).continuousAt
          (mem_interior_iff_mem_nhds.mp hp)) ((hone point (interior_subset hp)).continuousAt
          (mem_interior_iff_mem_nhds.mp hp)) hpenalty).neg.continuousWithinAt)
      bulkBound (fun point hp => by simpa only [abs_neg] using hbulkBound point hp)
  let withinDrift := IntrinsicFixedProfileWithin.vectorLoad data region prescribed function scale hscale homotopy
  have hwithinDrift := IntrinsicFixedProfileWithin.vectorLoad_contMDiffOn_one
    data region hunique prescribed function scale hscale homotopy hprescribed hfunction
  have hnorm : ContinuousOn (fun point => data.tangentNorm point (withinDrift point)) region := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
      ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
    intro point hp
    exact ((hwithinDrift point hp).inner_bundle (hwithinDrift point hp)).continuousWithinAt.sqrt
  have hnormClosure : ContinuousOn (fun point => data.tangentNorm point (withinDrift point))
      (closure (interior region)) := hregular.symm ▸ hnorm
  have hnormMem := compact_indicator_memLp data isOpen_interior.measurableSet hclosure _ hnormClosure
  have hdriftMem : MemLp ((interior region).indicator (fun point => data.tangentNorm point (-drift point)))
      2 data.volume := by
    have hequal : (interior region).indicator (fun point => data.tangentNorm point (withinDrift point))
        =ᵐ[data.volume] (interior region).indicator (fun point => data.tangentNorm point (-drift point)) :=
      Eventually.of_forall fun point => by
        by_cases hp : point ∈ interior region
        · rw [indicator_of_mem hp, indicator_of_mem hp]
          dsimp only [withinDrift,drift]
          rw [IntrinsicFixedProfileWithin.vectorLoad_eq_of_mem_interior data region prescribed function scale hscale homotopy hp]
          simp only [SmoothInitialData.tangentNorm, map_neg, neg_apply, neg_neg]
        · simp only [indicator_of_notMem hp]
    exact MemLp.ae_eq hequal hnormMem
  exact {
    bulk := (interior region).indicator fun point => -bulk point
    bulk_memLp := hbulk
    drift := fun point => -drift point
    drift_continuous := fun point hp => ((vectorLoad_contMDiffAt_one data prescribed function scale hscale
      homotopy (hZ point hp) (hf point hp)).of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)).neg_section
    drift_memLp := hdriftMem }

end
end JSPPenrose.IntrinsicFixedProfileSecondMap
