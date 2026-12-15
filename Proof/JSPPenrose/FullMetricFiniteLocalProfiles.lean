import JSPPenrose.FullMetricFiniteExactEnds
import JSPPenrose.FullMetricLocalExactData

/-!
Finite families of local metric and tensor fields have one common
smoothing window and scale. Each profile is extended by one actual
compact cutoff, and its equality with the local fields holds as a germ
throughout the compact core.
-/

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1480000

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem exists_full_finite_local_profile_smoothing
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (localReference localJoined localTensor localJoinedTensor : ι → TensorField)
    (domain : ι → Set SpatialPoint) (hopen : ∀ i, IsOpen (domain i))
    (hreference : ∀ i, ∀ point ∈ domain i, ContDiffAt ℝ ∞ (localReference i) point)
    (hjoined : ∀ i, ∀ point ∈ domain i, ContDiffAt ℝ ∞ (localJoined i) point)
    (htensor : ∀ i, ∀ point ∈ domain i, ContDiffAt ℝ ∞ (localTensor i) point)
    (hjoinedTensor : ∀ i, ∀ point ∈ domain i, ContDiffAt ℝ ∞ (localJoinedTensor i) point)
    (hreferencePositive : ∀ i, ∀ point ∈ domain i, (localReference i point).PosDef)
    (hjoinedPositive : ∀ i, ∀ point ∈ domain i, (localJoined i point).PosDef)
    (htensorSymmetric : ∀ i, ∀ point ∈ domain i, ∀ row column,
      localTensor i point row column = localTensor i point column row)
    (hjoinedTensorSymmetric : ∀ i, ∀ point ∈ domain i, ∀ row column,
      localJoinedTensor i point row column = localJoinedTensor i point column row)
    (hmatchMetric : ∀ i point, leafInclusion 0 point ∈ domain i →
      localJoined i (leafInclusion 0 point) = localReference i (leafInclusion 0 point))
    (hseamRow : ∀ i point, leafInclusion 0 point ∈ domain i → ∀ index,
      localReference i (leafInclusion 0 point) 0 index = if index = 0 then 1 else 0)
    (hmatchMomentum : ∀ i point, leafInclusion 0 point ∈ domain i → ∀ index,
      fullTraceReversedField (localReference i) (localTensor i) (leafInclusion 0 point) 0 index =
        fullTraceReversedField (localJoined i) (localJoinedTensor i) (leafInclusion 0 point) 0 index)
    (points : ι → Set SurfacePoint) (hpoints : ∀ i, IsCompact (points i))
    (past future : ℝ) (hpast : 0 ≤ past) (hfuture : 0 < future)
    (hregionDomain : ∀ i, (fun pair : ℝ × SurfacePoint => leafInclusion pair.1 pair.2) ''
      (Icc (-past) future ×ˢ points i) ⊆ domain i)
    (htrace : ∀ i, ∀ point ∈ points i,
      0 < fullNormalTrace (localReference i (leafInclusion 0 point))
        (tensorPartialDerivative 0 (localJoined i) (leafInclusion 0 point) -
          tensorPartialDerivative 0 (localReference i) (leafInclusion 0 point)))
    (gap : ι → ℝ) (hgap : ∀ i, 0 < gap i)
    (hreferenceMargin : ∀ i, ∀ time ∈ Icc (0 : ℝ) future, ∀ point ∈ points i,
      gap i ≤ energyDensity (localReference i) (localTensor i) (leafInclusion time point) -
        Real.sqrt (momentumNormSq (localReference i) (localTensor i) (leafInclusion time point)))
    (hjoinedMargin : ∀ i, ∀ time ∈ Icc (-past) 0, ∀ point ∈ points i,
      gap i ≤ energyDensity (localJoined i) (localJoinedTensor i) (leafInclusion time point) -
        Real.sqrt (momentumNormSq (localJoined i) (localJoinedTensor i) (leafInclusion time point))) :
    ∃ (reference difference joined tensor tensorDifference : ι → TensorField)
        (left right threshold : ℝ),
      (∀ i point, joined i point = reference i point + (point 0) • difference i point) ∧
      1 / 2 < left ∧ left < right ∧ right < 1 ∧ 0 < threshold ∧
      (∀ i, ∀ coordinate ∈ (fun pair : ℝ × SurfacePoint => leafInclusion pair.1 pair.2) ''
          (Icc (-past) future ×ˢ points i),
        reference i =ᶠ[𝓝 coordinate] localReference i ∧
        joined i =ᶠ[𝓝 coordinate] localJoined i ∧
        tensor i =ᶠ[𝓝 coordinate] fullTraceReversedField (localReference i) (localTensor i) ∧
        (fun other => tensor i other + tensorDifference i other) =ᶠ[𝓝 coordinate]
          fullTraceReversedField (localJoined i) (localJoinedTensor i)) ∧
      ∀ i scale, threshold ≤ scale →
      let leaf := fullSmoothedMetric (reference i)
        (fullCutoffDifference (difference i) (future / 3) (2 * future / 3)) scale
      let momentum := gaussianSmoothedMomentum (tensor i) (tensorDifference i) left right scale
      let actual := fullInverseTraceReversal leaf momentum
      (∀ time ∈ Icc (-past) future, ∀ point ∈ points i,
        (leaf (leafInclusion time point)).PosDef ∧
        gap i / 4 < energyDensity leaf actual (leafInclusion time point) -
          Real.sqrt (momentumNormSq leaf actual (leafInclusion time point))) ∧
      (∀ point, leaf =ᶠ[𝓝 (leafInclusion (-past) point)] joined i ∧
        actual =ᶠ[𝓝 (leafInclusion (-past) point)]
          fullInverseTraceReversal (joined i) (fun other => tensor i other + tensorDifference i other)) ∧
      ∀ point, leaf =ᶠ[𝓝 (leafInclusion future point)] reference i ∧
        actual =ᶠ[𝓝 (leafInclusion future point)] fullInverseTraceReversal (reference i) (tensor i) := by
  classical
  let core : ι → Set SpatialPoint := fun i =>
    (fun pair : ℝ × SurfacePoint => leafInclusion pair.1 pair.2) '' (Icc (-past) future ×ˢ points i)
  have hcore (i : ι) : IsCompact (core i) :=
    (isCompact_Icc.prod (hpoints i)).image gaussianUncurryLeafInclusion_contDiff.continuous
  choose cutoff reference joined unusedTensor unusedJoinedTensor
    hcutoff hsupport hsupportDomain hcutoffRange hreferenceDef hjoinedDef
    hunusedTensorDef hunusedJoinedTensorDef hreferenceSmooth hjoinedSmooth
    hunusedTensorSmooth hunusedJoinedTensorSmooth hpositive
    hunusedTensorSymmetric hunusedJoinedTensorSymmetric hmatch hrow hlocal using
    fun i => exists_full_local_profile_extensions (localReference i) (localJoined i)
      (localTensor i) (localJoinedTensor i) (core i) (domain i) (hcore i) (hopen i) (hregionDomain i)
      (hreference i) (hjoined i) (htensor i) (hjoinedTensor i)
      (hreferencePositive i) (hjoinedPositive i) (htensorSymmetric i) (hjoinedTensorSymmetric i)
      (hmatchMetric i) (hseamRow i)
  let tensor : ι → TensorField := fun i => fullLocalizedMomentum (cutoff i) (localReference i) (localTensor i)
  let joinedMomentum : ι → TensorField := fun i => fullLocalizedMomentum (cutoff i) (localJoined i) (localJoinedTensor i)
  let tensorDifference : ι → TensorField := fun i point => joinedMomentum i point - tensor i point
  let difference : ι → TensorField := fun i => fullMetricQuotient (reference i) (joined i)
  have hmomentumSum (i : ι) : (fun point => tensor i point + tensorDifference i point) = joinedMomentum i := by
    funext point
    dsimp only [tensorDifference]
    abel
  have hreferenceSymmetric (i : ι) (point : SpatialPoint) : (reference i point).IsSymm := by
    exact (hpositive i point).1.isHermitian.isSymm
  have hjoinedSymmetric (i : ι) (point : SpatialPoint) : (joined i point).IsSymm := by
    exact (hpositive i point).2.isHermitian.isSymm
  have hlocalReferenceSymmetric (i : ι) (point : SpatialPoint) (hpoint : point ∈ domain i) :
      (localReference i point).IsSymm := (hreferencePositive i point hpoint).isHermitian.isSymm
  have hlocalJoinedSymmetric (i : ι) (point : SpatialPoint) (hpoint : point ∈ domain i) :
      (localJoined i point).IsSymm := (hjoinedPositive i point hpoint).isHermitian.isSymm
  have htensorSmooth (i : ι) : ContDiff ℝ ∞ (tensor i) :=
    fullLocalizedMomentum_contDiff (cutoff i) (localReference i) (localTensor i) (domain i)
      (hcutoff i) (hsupportDomain i) (hreference i) (htensor i)
      (fun point hpoint => (hreferencePositive i point hpoint).det_pos.ne')
  have hjoinedMomentumSmooth (i : ι) : ContDiff ℝ ∞ (joinedMomentum i) :=
    fullLocalizedMomentum_contDiff (cutoff i) (localJoined i) (localJoinedTensor i) (domain i)
      (hcutoff i) (hsupportDomain i) (hjoined i) (hjoinedTensor i)
      (fun point hpoint => (hjoinedPositive i point hpoint).det_pos.ne')
  have hequality (i : ι) := fullMetricQuotient_identity (reference i) (joined i)
    (hreferenceSmooth i) (hjoinedSmooth i) (hmatch i)
  have hdifferenceSymmetric (i : ι) (point : SpatialPoint) : (difference i point).IsSymm := by
    apply Matrix.IsSymm.ext
    intro row column
    exact fullMetricQuotient_symmetric (reference i) (joined i)
      (hreferenceSmooth i) (hjoinedSmooth i) (hmatch i)
      (fun other first second => (hreferenceSymmetric i other).apply second first)
      (fun other first second => (hjoinedSymmetric i other).apply second first)
      point column row
  have hreferenceRecovered (i : ι) (point : SpatialPoint) (hpoint : point ∈ core i) :=
    fullLocalizedConstraint_germ (cutoff i) (localReference i) (reference i) (localTensor i) point
      (hreference i point (hregionDomain i hpoint)) (hreferencePositive i point (hregionDomain i hpoint)).det_pos.ne'
      (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 point, y ∈ domain i from (hopen i).mem_nhds (hregionDomain i hpoint)) (fun other hother row column =>
        (hlocalReferenceSymmetric i other hother).apply column row))
      (hlocal i point hpoint).1 (hlocal i point hpoint).2.1
  have hjoinedRecovered (i : ι) (point : SpatialPoint) (hpoint : point ∈ core i) :=
    fullLocalizedConstraint_germ (cutoff i) (localJoined i) (joined i) (localJoinedTensor i) point
      (hjoined i point (hregionDomain i hpoint)) (hjoinedPositive i point (hregionDomain i hpoint)).det_pos.ne'
      (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 point, y ∈ domain i from (hopen i).mem_nhds (hregionDomain i hpoint)) (fun other hother row column =>
        (hlocalJoinedSymmetric i other hother).apply column row))
      (hlocal i point hpoint).1 (hlocal i point hpoint).2.2.1
  have hreferenceLower (i : ι) (time : ℝ) (htime : time ∈ Icc (0 : ℝ) future)
      (point : SurfacePoint) (hpoint : point ∈ points i) :
      gap i ≤ energyDensity (reference i) (fullInverseTraceReversal (reference i) (tensor i))
          (leafInclusion time point) -
        Real.sqrt (momentumNormSq (reference i) (fullInverseTraceReversal (reference i) (tensor i))
          (leafInclusion time point)) := by
    have hcorePoint : leafInclusion time point ∈ core i :=
      ⟨(time,point),⟨⟨(neg_nonpos.mpr hpast).trans htime.1, htime.2⟩, hpoint⟩,rfl⟩
    obtain ⟨henergy, hmomentum⟩ := hreferenceRecovered i _ hcorePoint
    rw [henergy, hmomentum]
    exact hreferenceMargin i time htime point hpoint
  have hjoinedLower (i : ι) (time : ℝ) (htime : time ∈ Icc (-past) 0)
      (point : SurfacePoint) (hpoint : point ∈ points i) :
      gap i ≤ energyDensity (joined i)
          (fullInverseTraceReversal (joined i) (fun other => tensor i other + tensorDifference i other))
          (leafInclusion time point) -
        Real.sqrt (momentumNormSq (joined i)
          (fullInverseTraceReversal (joined i) (fun other => tensor i other + tensorDifference i other))
          (leafInclusion time point)) := by
    have hcorePoint : leafInclusion time point ∈ core i :=
      ⟨(time,point),⟨⟨htime.1, htime.2.trans hfuture.le⟩, hpoint⟩,rfl⟩
    obtain ⟨henergy, hmomentum⟩ := hjoinedRecovered i _ hcorePoint
    rw [hmomentumSum, henergy, hmomentum]
    exact hjoinedMargin i time htime point hpoint
  have htraceActual (i : ι) (point : SurfacePoint) (hpoint : point ∈ points i) :
      0 < fullNormalTrace (reference i (leafInclusion 0 point)) (difference i (leafInclusion 0 point)) := by
    have hcorePoint : leafInclusion 0 point ∈ core i :=
      ⟨(0,point),⟨⟨neg_nonpos.mpr hpast, hfuture.le⟩, hpoint⟩,rfl⟩
    have hreferenceGerm := (hlocal i _ hcorePoint).2.1
    have hjoinedGerm := (hlocal i _ hcorePoint).2.2.1
    dsimp only [difference]
    erw [fullMetricQuotient_seam _ _ (hreferenceSmooth i) (hjoinedSmooth i),
      hreferenceGerm.self_of_nhds, full_tensorPartial_congr hjoinedGerm 0,
      full_tensorPartial_congr hreferenceGerm 0]
    exact htrace i point hpoint
  obtain ⟨left, right, threshold, hleft, horder, hright, hthreshold, hresult⟩ :=
    exists_full_finite_strict_dec_exact_ends reference difference joined tensor tensorDifference
      hreferenceSmooth (fun i => fullMetricQuotient_contDiff _ _ (hreferenceSmooth i) (hjoinedSmooth i))
      hjoinedSmooth htensorSmooth (fun i => (hjoinedMomentumSmooth i).sub (htensorSmooth i))
      hequality hreferenceSymmetric hdifferenceSymmetric hjoinedSymmetric
      (fun i point => (hpositive i point).1.det_pos.ne') hrow
      (fun i point index => fullLocalizedMomentum_match (cutoff i) (localReference i) (localJoined i)
        (localTensor i) (localJoinedTensor i) (domain i) (hsupportDomain i) (hmatchMomentum i) point index)
      points hpoints past future hpast hfuture
      (fun i _ _ point _ => (hpositive i _).1) (fun i _ _ point _ => (hpositive i _).2)
      htraceActual gap hgap hreferenceLower hjoinedLower
  refine ⟨reference, difference, joined, tensor, tensorDifference, left, right, threshold,
    hequality, hleft, horder, hright, hthreshold, ?_, ?_⟩
  · intro i point hpoint
    refine ⟨(hlocal i point hpoint).2.1, (hlocal i point hpoint).2.2.1,
      fullLocalizedMomentum_germ (cutoff i) (localReference i) (localTensor i) point (hlocal i point hpoint).1, ?_⟩
    rw [hmomentumSum]
    exact fullLocalizedMomentum_germ (cutoff i) (localJoined i) (localJoinedTensor i) point
      (hlocal i point hpoint).1
  · exact hresult

end

end JSPPenrose.CollarCoordinates
