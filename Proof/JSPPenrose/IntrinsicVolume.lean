/-
The inverse-chart length estimate below adapts the argument in mathlib's
Geometry/Manifold/Riemannian/Basic.lean.
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in that dependency's LICENSE.
-/
module

public import JSPPenrose.GlobalInitialData
public import JSPPenrose.HausdorffVolume

/-!
Intrinsic volume uses the normalized three-dimensional Hausdorff measure of
the specified Riemannian length distance. Local inverse-chart estimates show
that this measure is finite on compact sets, including at boundary points.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ENNReal NNReal Manifold ContDiff Topology

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace RiemannianVolume

section InverseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]
  [IsRiemannianManifold I N]

set_option backward.isDefEq.respectTransparency false in
/-- A bounded differential controls the inverse chart on any convex chart subset. -/
theorem inverseChart_lipschitzOn (x : N) {s : Set E} {constant : ℝ≥0}
    (hs : Convex ℝ s) (htarget : s ⊆ (extChartAt I x).target)
    (hbound : ∀ y ∈ s, ‖mfderiv[range I] (extChartAt I x).symm y‖ₑ ≤ constant) :
    LipschitzOnWith constant (extChartAt I x).symm s := by
  intro y hy z hz
  rw [IsRiemannianManifold.out (I := I)]
  let η := ContinuousAffineMap.lineMap (R := ℝ) y z
  let γ := (extChartAt I x).symm ∘ η
  have hη : Icc (0 : ℝ) 1 ⊆ η ⁻¹' s := by
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap]
    exact hs.segment_subset hy hz
  have η_smooth : CMDiff[Icc (0 : ℝ) 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hlength : riemannianEDist I ((extChartAt I x).symm y)
      ((extChartAt I x).symm z) ≤ pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp η_smooth
        (hη.trans (preimage_mono htarget))
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  apply hlength.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
  have hderiv : mfderiv[Icc (0 : ℝ) 1] γ t =
      (mfderiv[range I] (extChartAt I x).symm (η t)) ∘L
        (mfderiv[Icc (0 : ℝ) 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (htarget (hη ht))
    · exact η_smooth.mdifferentiableOn one_ne_zero t ht
    · exact hη.trans (preimage_mono (htarget.trans (extChartAt_target_subset_range x)))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have hvalue : (mfderiv[Icc (0 : ℝ) 1] γ t) 1 =
      (mfderiv[range I] (extChartAt I x).symm (η t))
        ((mfderiv[Icc (0 : ℝ) 1] η t) 1) := congrArg (fun L => L 1) hderiv
  rw [hvalue]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact hbound _ (hη ht)
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

end InverseChart

end RiemannianVolume

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The compact core and Euclidean exterior supply a countable compact exhaustion. -/
theorem sigmaCompactSpace (endChart : AsymptoticEnd M) : SigmaCompactSpace M := by
  let : LocallyCompactSpace endChart.chart.target :=
    endChart.chart.open_target.locallyCompactSpace
  let f : endChart.chart.target → M := fun y => endChart.chart.symm y
  have hf : Continuous f :=
    continuous_subtype_val.comp endChart.chart.toHomeomorphSourceTarget.symm.continuous
  refine ⟨⟨fun n => endChart.compactSet ∪
    f '' compactCovering endChart.chart.target n, ?_, ?_⟩⟩
  · intro n
    exact endChart.compactSet_isCompact.union
      ((isCompact_compactCovering _ n).image hf)
  · ext x
    simp only [mem_iUnion, mem_union, mem_image, mem_univ, iff_true]
    by_cases hx : x ∈ endChart.compactSet
    · exact ⟨0, Or.inl hx⟩
    · have hsource : x ∈ endChart.chart.source := by
        simpa [endChart.chart_source] using hx
      let y : endChart.chart.target := ⟨endChart.chart x, endChart.chart.map_source hsource⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering y
      exact ⟨n, Or.inr ⟨y, hn, endChart.chart.left_inv hsource⟩⟩

theorem secondCountableTopology (endChart : AsymptoticEnd M) : SecondCountableTopology M := by
  let : SigmaCompactSpace M := endChart.sigmaCompactSpace
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M

end AsymptoticEnd

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance : LocallyCompactSpace M :=
  Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)

local instance : MeasurableSpace M := borel M

local instance : BorelSpace M := ⟨rfl⟩

/-- Volume from the actual metric length distance, calibrated on Euclidean three-space. -/
def volume (data : SmoothInitialData M) : Measure M :=
  letI : EMetricSpace M := data.metricEMetricSpace
  GeometricMeasure.ofDimension 3 M

@[simp] theorem volume_timeReverse (data : SmoothInitialData M) :
    data.timeReverse.volume = data.volume := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every point has a finite-volume neighborhood, also on the manifold boundary. -/
theorem volume_finiteAt_nhds (data : SmoothInitialData M) (x : M) :
    data.volume.FiniteAtFilter (𝓝 x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := data.metricEMetricSpace
  obtain ⟨constant, _hconstant, hbound⟩ :=
    eventually_eNorm_mfderivWithin_symm_extChartAt_lt (𝓡∂ 3) x
  obtain ⟨radius, hradius, hchart⟩ : ∃ radius > 0,
      ball (extChartAt (𝓡∂ 3) x x) radius ∩ range (𝓡∂ 3) ⊆
        (extChartAt (𝓡∂ 3) x).target ∩
          {y | ‖mfderiv[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) x).symm y‖ₑ < constant} :=
    mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x) hbound)
  let chartSet := ball (extChartAt (𝓡∂ 3) x x) radius ∩ range (𝓡∂ 3)
  have htarget : chartSet ⊆ (extChartAt (𝓡∂ 3) x).target :=
    fun _ hy => (hchart hy).1
  have hlip : LipschitzOnWith constant (extChartAt (𝓡∂ 3) x).symm chartSet :=
    RiemannianVolume.inverseChart_lipschitzOn x
      ((convex_ball _ _).inter (𝓡∂ 3).convex_range) htarget
      (fun y hy => (hchart hy).2.le)
  have hfinite : GeometricMeasure.ofDimension 3 SpatialPoint chartSet < ⊤ := by
    rw [GeometricMeasure.euclidean_eq_volume]
    exact (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
  have himage : data.volume ((extChartAt (𝓡∂ 3) x).symm '' chartSet) < ⊤ := by
    apply (GeometricMeasure.lipschitzOn_image_le 3 hlip).trans_lt
    exact ENNReal.mul_lt_top (by finiteness) hfinite
  have hpreimage : (extChartAt (𝓡∂ 3) x) ⁻¹' chartSet ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    change ball (extChartAt (𝓡∂ 3) x x) radius ∩ range (𝓡∂ 3) ∈ _
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hradius)
  have hsubset : (chartAt (EuclideanHalfSpace 3) x).source ∩
      (extChartAt (𝓡∂ 3) x) ⁻¹' chartSet ⊆
        (extChartAt (𝓡∂ 3) x).symm '' chartSet := by
    intro y hy
    refine ⟨extChartAt (𝓡∂ 3) x y, hy.2, ?_⟩
    exact (extChartAt (𝓡∂ 3) x).left_inv (by simpa using hy.1)
  exact ⟨_, inter_mem (chart_source_mem_nhds _ _) hpreimage,
    (measure_mono hsubset).trans_lt himage⟩

theorem volume_isLocallyFinite (data : SmoothInitialData M) :
    IsLocallyFiniteMeasure data.volume :=
  ⟨data.volume_finiteAt_nhds⟩

theorem volume_compact_lt_top (data : SmoothInitialData M) {s : Set M}
    (hs : IsCompact s) : data.volume s < ⊤ := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact hs.measure_lt_top

theorem volume_sigmaFinite (data : SmoothInitialData M) (endChart : AsymptoticEnd M) :
    SigmaFinite data.volume := by
  let : SigmaCompactSpace M := endChart.sigmaCompactSpace
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  infer_instance

theorem volume_regular (data : SmoothInitialData M) (endChart : AsymptoticEnd M) :
    Measure.Regular data.volume := by
  let : EMetricSpace M := data.metricEMetricSpace
  let : SigmaCompactSpace M := endChart.sigmaCompactSpace
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  infer_instance

end SmoothInitialData

end

end JSPPenrose
