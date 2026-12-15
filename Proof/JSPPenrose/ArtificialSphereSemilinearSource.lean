module

public import JSPPenrose.RegionalRegularizedSource
public import JSPPenrose.ArtificialSphereInnerGraph

/-!
On the smaller half-ball, the localized outer graph has the same value
as the intrinsic function and the same gradient as its smooth generators.
This yields the actual semilinear source formula for the completed graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance innerSemilinearMeasurableSpace : MeasurableSpace M := borel M
local instance innerSemilinearBorelSpace : BorelSpace M := ⟨rfl⟩

theorem inner_graph_regularized_source_formula
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (outerRadius radius : ℝ)
    (houterRadius : 0 ≤ outerRadius) (hradii : radius ≤ outerRadius)
    (htarget : closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target)
    (hinside : ∀ point ∈ ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0,
      chart.chart.symm point ∈ closure domain)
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
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : IntrinsicH1 data domain hcompact) :
    let source := IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift function
    (fun point => source (chart.chart.symm point)) =ᵐ[volume.restrict
      (ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0)]
        fun point => drift (chart.chart.symm point) * RegularizedNorm.metricValue
          (coordinatePrincipal (chart.metricInCoordinates data) point)
          (WithLp.toLp 2 (fun direction : SpatialIndex => localGraph function direction.succ point) +
            gradient (lift ∘ chart.chart.symm) point)
          (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) := by
  dsimp only
  let outerRegion := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace (0 : SpatialIndex)
  let innerRegion := ball (0 : SpatialPoint) radius ∩ upperHalfSpace (0 : SpatialIndex)
  have houter : MeasurableSet outerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hinnerOpen : IsOpen innerRegion := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hinner : MeasurableSet innerRegion := hinnerOpen.measurableSet
  have hsubset : innerRegion ⊆ outerRegion := inter_subset_inter_left _ (ball_subset_ball hradii)
  have hcompactSubset : innerRegion ⊆ closedBall (0 : SpatialPoint) outerRadius :=
    hsubset.trans (inter_subset_left.trans ball_subset_closedBall)
  let innerGraph := (restrictGraph outerRegion innerRegion houter).comp localGraph
  have hpartials (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex) :
      (innerGraph generator direction.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict innerRegion]
        partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm) :=
    (restrictGraph_ae houter hinner hsubset (localGraph generator) direction.succ).trans
      (generator_partials_on_inner_halfBall data hcompact chart outerRadius radius hradii htarget
        cutoff hcutoff hsupport hsource hone localGraph hgenerators generator direction)
  have hdominationInner : Measure.map inverse (volume.restrict innerRegion) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hcompactSubset) hinverse).trans hdomination
  have hinverseInner : EqOn inverse chart.chart.symm innerRegion := by
    intro point hpoint
    exact hinverseEq (hcompactSubset hpoint)
  obtain ⟨localSource, _hcontinuous, hsourceIdentity, hsourceFormula⟩ :=
    IntrinsicH1.exists_regularized_source_identity_on_region data hcompact chart
      innerRegion (closedBall 0 outerRadius) hinnerOpen (isCompact_closedBall _ _)
      ⟨0, mem_closedBall_self houterRadius⟩ hcompactSubset htarget hinside
      inverse hinverse hinverseInner measureBound hmeasureBound hdominationInner innerGraph hpartials
      drift regularizer forcing lift hdrift hregularizer hforcing hlift
  let source := IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
    hdrift hregularizer hforcing hlift function
  have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdominationInner source
  have hsourcePullback : (fun point => source (chart.chart.symm point)) =ᵐ[volume.restrict innerRegion]
      (localSource function : SpatialPoint → ℝ) := by
    rw [hsourceIdentity function] at hpullback
    filter_upwards [hpullback, ae_restrict_mem hinner] with point hpoint hmember
    rw [hinverseInner hmember] at hpoint
    exact hpoint.symm
  have hgradient : (coordinateGradientMap innerRegion (innerGraph function) : SpatialPoint → SpatialPoint)
      =ᵐ[volume.restrict innerRegion]
        fun point => WithLp.toLp 2 (fun direction : SpatialIndex => localGraph function direction.succ point) := by
    filter_upwards [coordinateGradientMap_ae innerRegion (innerGraph function),
      ae_all_iff.mpr (fun direction : SpatialIndex =>
        restrictGraph_ae houter hinner hsubset (localGraph function) direction.succ)]
          with point hvector hcomponent
    rw [hvector]
    ext direction
    exact hcomponent direction
  apply hsourcePullback.trans
  filter_upwards [hsourceFormula function, hgradient] with point hformula hvector
  change localSource function point = _
  rw [hformula]
  change drift (chart.chart.symm point) * RegularizedNorm.metricValue
    (coordinatePrincipal (chart.metricInCoordinates data) point)
    ((coordinateGradientMap innerRegion (innerGraph function) : SpatialPoint → SpatialPoint) point +
      gradient (lift ∘ chart.chart.symm) point)
    (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) = _
  rw [hvector]


theorem exists_sphere_semilinear_data
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius)
    (hcompact : IsCompact (closure (interior ((endChart.outerTail radius)ᶜ))))
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    let domain := interior ((endChart.outerTail radius)ᶜ)
    ∃ chart : SmoothCoordinateChart M, ∃ outerRadius : ℝ,
      0 < outerRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source, point ∈ domain ↔ 0 < chart.chart point 0) ∧
      (∀ point ∈ chart.chart.target, point 0 = 0 →
        (∀ row, row ≠ 0 → (chart.metricInCoordinates data point)⁻¹ row 0 = 0) ∧
        (∀ column, column ≠ 0 → (chart.metricInCoordinates data point)⁻¹ 0 column = 0)) ∧
      ∃ cutoff : M → ℝ,
      ∃ hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff,
      ∃ hsupport : HasCompactSupport cutoff,
      ∃ hsource : tsupport cutoff ⊆ chart.chart.source,
        chart.chart '' tsupport cutoff ⊆ closedBall (0 : SpatialPoint) (outerRadius / 2) ∧
        (∀ point ∈ closedBall (0 : SpatialPoint) (outerRadius / 4),
          cutoff (chart.chart.symm point) = 1) ∧
        ∃ inverse : SpatialPoint → M, ∃ hinverse : Measurable inverse,
          EqOn inverse chart.chart.symm (closedBall (0 : SpatialPoint) outerRadius) ∧
          ∃ measureBound : ℝ≥0∞, ∃ hmeasureBound : measureBound ≠ ⊤,
            Measure.map inverse (volume.restrict (closedBall (0 : SpatialPoint) outerRadius)) ≤
              measureBound • data.volume ∧
            ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
                H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0),
              (∀ generator : EnergyGenerator data domain hcompact,
                localGraph generator = restrictAmbientH1
                  (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)
                  (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
                    (EnergyGenerator.toSmooth data hcompact generator))) ∧
              (∀ function, localGraph function ∈ H01
                (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)) ∧
              (∀ function, (localGraph function 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict
                (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0)]
                  (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm) ∧
              (∀ generator : EnergyGenerator data domain hcompact, ∀ direction : SpatialIndex,
                (localGraph generator direction.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict
                  (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0)]
                    partialD direction
                      ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm)) ∧
              ∀ function,
                (fun point => IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
                  hdrift hregularizer hforcing hlift function (chart.chart.symm point))
                    =ᵐ[volume.restrict (ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0)]
                      fun point => drift (chart.chart.symm point) * RegularizedNorm.metricValue
                        (coordinatePrincipal (chart.metricInCoordinates data) point)
                        (WithLp.toLp 2 (fun direction : SpatialIndex => localGraph function direction.succ point) +
                          gradient (lift ∘ chart.chart.symm) point)
                        (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) := by
  dsimp only
  obtain ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget,
      hchartSource, hside, hmixed, cutoff, hcutoff, hsupport, hsource,
      hcoordinateSupport, hone, _hrange, inverse, hinverse, hinverseEq,
      measureBound, hmeasureBound, hdomination, localGraph, hgenerators, hdirichlet, _hvalue⟩ :=
    exists_sphere_localized_H01_map data endChart radius hlarge center hcenter hcompact
  have hradii : outerRadius / 4 ≤ outerRadius := by linarith
  have honeBall (point : SpatialPoint) (hpoint : point ∈ ball (0 : SpatialPoint) (outerRadius / 4)) :
      cutoff (chart.chart.symm point) = 1 := hone point (ball_subset_closedBall hpoint)
  have hinside (point : SpatialPoint)
      (hpoint : point ∈ ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace 0) :
      chart.chart.symm point ∈ closure (interior ((endChart.outerTail radius)ᶜ)) := by
    have hpointTarget : point ∈ chart.chart.target :=
      htarget (closedBall_subset_closedBall hradii (ball_subset_closedBall hpoint.1))
    apply subset_closure
    apply (hside _ (chart.chart.map_target hpointTarget)).mpr
    rw [chart.chart.right_inv hpointTarget]
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2)
  refine ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget,
    hchartSource, hside, hmixed, cutoff, hcutoff, hsupport, hsource,
    hcoordinateSupport, hone, inverse, hinverse, hinverseEq,
    measureBound, hmeasureBound, hdomination, localGraph, hgenerators, hdirichlet, ?_, ?_, ?_⟩
  · intro function
    exact inner_graph_value_ae data hcompact chart outerRadius (outerRadius / 4) hradii htarget
      cutoff hcutoff hsupport hsource honeBall localGraph hgenerators inverse hinverse hinverseEq
      measureBound hmeasureBound hdomination function
  · intro generator direction
    exact generator_partials_on_inner_halfBall data hcompact chart outerRadius (outerRadius / 4) hradii htarget
      cutoff hcutoff hsupport hsource honeBall localGraph hgenerators generator direction
  · intro function
    exact inner_graph_regularized_source_formula data hcompact chart outerRadius (outerRadius / 4)
      houterRadius.le hradii htarget hinside cutoff hcutoff hsupport hsource honeBall localGraph hgenerators
      inverse hinverse hinverseEq measureBound hmeasureBound hdomination
      drift regularizer forcing lift hdrift hregularizer hforcing hlift function

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
