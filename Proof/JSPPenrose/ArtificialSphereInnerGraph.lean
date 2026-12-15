module

public import JSPPenrose.ArtificialSphereTestForm
public import JSPPenrose.ChartLpTransfer

/-!
An outer localized coordinate graph retains exact value and derivative
representatives on every smaller half-ball where the cutoff equals one.
The representative identities extend from generators to the completion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance innerGraphMeasurableSpace : MeasurableSpace M := borel M
local instance innerGraphBorelSpace : BorelSpace M := ⟨rfl⟩

theorem generator_partials_on_inner_halfBall
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (outerRadius radius : ℝ) (hradii : radius ≤ outerRadius)
    (htarget : closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target)
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : HasCompactSupport cutoff) (hsource : tsupport cutoff ⊆ chart.chart.source)
    (hone : ∀ point ∈ ball (0 : SpatialPoint) radius, cutoff (chart.chart.symm point) = 1)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0))
    (hgenerators : ∀ generator : EnergyGenerator data domain hcompact,
      localGraph generator = restrictAmbientH1
        (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
          (EnergyGenerator.toSmooth data hcompact generator)))
    (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex) :
    (localGraph generator direction.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict
      (ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0)]
        partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm) := by
  let outerRegion := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace (0 : SpatialIndex)
  let innerRegion := ball (0 : SpatialPoint) radius ∩ upperHalfSpace (0 : SpatialIndex)
  let scalar := EnergyGenerator.toSmooth data hcompact generator
  have houter : MeasurableSet outerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hinner : MeasurableSet innerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hsubset : innerRegion ⊆ outerRegion := inter_subset_inter_left _ (ball_subset_ball hradii)
  have htargetInner : innerRegion ⊆ chart.chart.target :=
    hsubset.trans (inter_subset_left.trans (ball_subset_closedBall.trans htarget))
  rw [hgenerators]
  have hrestrict := restrictAmbientH1_ae outerRegion houter
    (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource scalar) direction.succ
  have hpartial := interiorGeneratorGraph_partial_ae chart cutoff hcutoff hsupport hsource scalar direction
  have hpartVolume : (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource scalar direction.succ :
      SpatialPoint → ℝ) =ᵐ[volume] partialD direction (zeroExtendedScalar chart (localizedScalar cutoff scalar)) := by
    simpa only [Measure.restrict_univ] using hpartial
  have hfirst :
      (restrictAmbientH1 outerRegion
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource scalar) direction.succ :
          SpatialPoint → ℝ) =ᵐ[volume.restrict innerRegion]
        partialD direction (zeroExtendedScalar chart (localizedScalar cutoff scalar)) :=
    Filter.EventuallyEq.trans (ae_mono (Measure.restrict_mono_set volume hsubset) hrestrict)
      (ae_restrict_of_ae hpartVolume)
  apply Filter.EventuallyEq.trans hfirst
  filter_upwards [ae_restrict_mem hinner] with point hpoint
  rw [zeroExtendedScalar_partialD_on_target chart _ direction (htargetInner hpoint)]
  have hlocal : (localizedScalar cutoff scalar) ∘ chart.chart.symm =ᶠ[𝓝 point]
      (scalar : M → ℝ) ∘ chart.chart.symm := by
    filter_upwards [isOpen_ball.mem_nhds hpoint.1] with other hother
    change cutoff (chart.chart.symm other) * (scalar : M → ℝ) (chart.chart.symm other) = _
    rw [hone other hother, one_mul]
    rfl
  unfold partialD
  rw [hlocal.fderiv_eq]


theorem inner_graph_value_eq_pullback
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (outerRadius radius : ℝ) (hradii : radius ≤ outerRadius)
    (htarget : closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target)
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : HasCompactSupport cutoff) (hsource : tsupport cutoff ⊆ chart.chart.source)
    (hone : ∀ point ∈ ball (0 : SpatialPoint) radius, cutoff (chart.chart.symm point) = 1)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0))
    (hgenerators : ∀ generator : EnergyGenerator data domain hcompact,
      localGraph generator = restrictAmbientH1
        (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
          (EnergyGenerator.toSmooth data hcompact generator)))
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (closedBall (0 : SpatialPoint) outerRadius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (closedBall (0 : SpatialPoint) outerRadius)) ≤
      measureBound • data.volume)
    (function : IntrinsicH1 data domain hcompact) :
    let innerRegion := ball (0 : SpatialPoint) radius ∩ upperHalfSpace (0 : SpatialIndex)
    let outerRegion := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace (0 : SpatialIndex)
    let houter : MeasurableSet outerRegion :=
      isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
    (restrictGraph outerRegion innerRegion houter (localGraph function) 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict innerRegion] (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm := by
  dsimp only
  let outerRegion := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace (0 : SpatialIndex)
  let innerRegion := ball (0 : SpatialPoint) radius ∩ upperHalfSpace (0 : SpatialIndex)
  have houter : MeasurableSet outerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hinner : MeasurableSet innerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hsubset : innerRegion ⊆ outerRegion := inter_subset_inter_left _ (ball_subset_ball hradii)
  have hcompactSubset : innerRegion ⊆ closedBall (0 : SpatialPoint) outerRadius :=
    hsubset.trans (inter_subset_left.trans ball_subset_closedBall)
  have hdominationInner : Measure.map inverse (volume.restrict innerRegion) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hcompactSubset) hinverse).trans hdomination
  let innerGraph := (restrictGraph outerRegion innerRegion houter).comp localGraph
  let valueMap := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D innerRegion) 0).comp innerGraph
  let pullback := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdominationInner
  let pulledValue := pullback.comp (IntrinsicH1.valueMap data hcompact)
  have hequality : valueMap = pulledValue := by
    apply ContinuousLinearMap.ext
    intro value
    refine UniformSpace.Completion.induction_on value
      (isClosed_eq valueMap.continuous pulledValue.continuous) ?_
    intro generator
    let scalar := EnergyGenerator.toSmooth data hcompact generator
    have hraw : (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource scalar 0 : SpatialPoint → ℝ)
        =ᵐ[volume] zeroExtendedScalar chart (localizedScalar cutoff scalar) := by
      simpa only [Measure.restrict_univ] using
        interiorGeneratorGraph_value_ae chart cutoff hcutoff hsupport hsource scalar
    have houterValue : (localGraph generator 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict outerRegion]
        zeroExtendedScalar chart (localizedScalar cutoff scalar) := by
      rw [hgenerators]
      exact (restrictAmbientH1_ae outerRegion houter _ 0).trans (ae_restrict_of_ae hraw)
    have hinnerValue : (valueMap generator : SpatialPoint → ℝ) =ᵐ[volume.restrict innerRegion]
        zeroExtendedScalar chart (localizedScalar cutoff scalar) :=
      (restrictGraph_ae houter hinner hsubset (localGraph generator) 0).trans
        (ae_mono (Measure.restrict_mono_set volume hsubset) houterValue)
    have hquasi : QuasiMeasurePreserving inverse (volume.restrict innerRegion) data.volume :=
      ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdominationInner⟩
    have hsourceValue := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
    have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound
      hdominationInner (EnergyGenerator.valueLp data hcompact generator)
    have hpulled : pulledValue generator = pullback (EnergyGenerator.valueLp data hcompact generator) := by
      change pullback (IntrinsicH1.valueMap data hcompact generator) = _
      rw [IntrinsicH1.valueMap_coe]
    rw [hpulled]
    apply Lp.ext
    filter_upwards [hinnerValue, hpullback, hsourceValue, ae_restrict_mem hinner]
      with point hpoint hpull hscalar hmember
    change valueMap generator point =
      pullback (EnergyGenerator.valueLp data hcompact generator) point
    change (EnergyGenerator.valueLp data hcompact generator : M → ℝ) (inverse point) =
      (scalar : M → ℝ) (inverse point) at hscalar
    rw [hpoint, hpull, hscalar]
    rw [zeroExtendedScalar_eq_on_target chart _ (htarget (hcompactSubset hmember))]
    change cutoff (chart.chart.symm point) * (scalar : M → ℝ) (chart.chart.symm point) =
      (scalar : M → ℝ) (inverse point)
    rw [hone point hmember.1, one_mul, hinverseEq (hcompactSubset hmember)]
  have hclass := congrArg (fun map : IntrinsicH1 data domain hcompact →L[ℝ] L2D innerRegion => map function) hequality
  change innerGraph function 0 = pulledValue function at hclass
  change (innerGraph function 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict innerRegion] _
  rw [hclass]
  have hrepresentative := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound
    hdominationInner (IntrinsicH1.valueMap data hcompact function)
  apply hrepresentative.trans
  filter_upwards [ae_restrict_mem hinner] with point hpoint
  change IntrinsicH1.valueMap data hcompact function (inverse point) =
    IntrinsicH1.valueMap data hcompact function (chart.chart.symm point)
  rw [hinverseEq (hcompactSubset hpoint)]


theorem inner_graph_value_ae
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (outerRadius radius : ℝ) (hradii : radius ≤ outerRadius)
    (htarget : closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target)
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : HasCompactSupport cutoff) (hsource : tsupport cutoff ⊆ chart.chart.source)
    (hone : ∀ point ∈ ball (0 : SpatialPoint) radius, cutoff (chart.chart.symm point) = 1)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0))
    (hgenerators : ∀ generator : EnergyGenerator data domain hcompact,
      localGraph generator = restrictAmbientH1
        (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
          (EnergyGenerator.toSmooth data hcompact generator)))
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (closedBall (0 : SpatialPoint) outerRadius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (closedBall (0 : SpatialPoint) outerRadius)) ≤
      measureBound • data.volume)
    (function : IntrinsicH1 data domain hcompact) :
    (localGraph function 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict
      (ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0)]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm := by
  have hvalue := inner_graph_value_eq_pullback data hcompact chart outerRadius radius hradii htarget
    cutoff hcutoff hsupport hsource hone localGraph hgenerators inverse hinverse hinverseEq
    measureBound hmeasureBound hdomination function
  let outerRegion := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace (0 : SpatialIndex)
  let innerRegion := ball (0 : SpatialPoint) radius ∩ upperHalfSpace (0 : SpatialIndex)
  have houter : MeasurableSet outerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hinner : MeasurableSet innerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hcomponent := restrictGraph_ae houter hinner
    (inter_subset_inter_left _ (ball_subset_ball hradii)) (localGraph function) (0 : Fin 4)
  exact hcomponent.symm.trans hvalue

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
