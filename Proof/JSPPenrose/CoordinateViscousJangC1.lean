module

public import JSPPenrose.CoordinateJangGradientHolder
public import JSPPenrose.ContinuousGradientC1
public import JSPPenrose.LocalW12Restriction

/-!
The actual positive-viscosity Jang weak solution has local C1 scalar
representatives. Their classical derivatives are the Holder continuous
representatives of its original weak-gradient components.
-/

@[expose] public section

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_local_C1_jang_representative
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (radius innerRadius : ℝ)
    (hinnerRadius : 0 < innerRadius) (hradii : innerRadius < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (viscosity : ℝ) (hviscosity : 0 < viscosity)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (forcing : L2D (ball center radius)) (forcingBound : ℝ) (hforcingBound : 0 ≤ forcingBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball center radius), |forcing point| ≤ forcingBound)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ (chart.jangCoordinateFlux data viscosity point
        (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in ball center radius, forcing point * test point) :
    ∀ point ∈ ball center innerRadius, ∃ localRadius > 0,
      ball point localRadius ⊆ ball center radius ∧
      ∃ representative : SpatialPoint → ℝ,
        ContDiffOn ℝ 1 representative (ball point localRadius) ∧
        (representative =ᵐ[volume.restrict (ball point localRadius)] graph 0) ∧
        (∀ direction, (fun other => partialD direction representative other)
          =ᵐ[volume.restrict (ball point localRadius)] graph direction.succ) ∧
        ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
          ∀ x ∈ ball point localRadius, ∀ y ∈ ball point localRadius,
            |partialD direction representative y - partialD direction representative x| ≤
              constant * dist y x ^ exponent := by
  classical
  intro point hpoint
  obtain ⟨holderRadius, hholderRadius, hholder⟩ := chart.jang_gradient_locally_holder data
    center radius innerRadius hinnerRadius hradii htarget viscosity hviscosity graph hgraph
    forcing forcingBound hforcingBound hforcing hequation point hpoint
  choose first hfirst hfirstAE exponent hexponent constant hconstant hfirstHolder using hholder
  let middleRadius := (innerRadius + radius) / 2
  have hmiddle : innerRadius < middleRadius := by dsimp only [middleRadius]; linarith
  have hmiddleOuter : middleRadius < radius := by dsimp only [middleRadius]; linarith
  let localRadius := min holderRadius ((middleRadius - dist point center) / 2)
  have hpointDist : dist point center < innerRadius := hpoint
  have hlocalRadius : 0 < localRadius := lt_min hholderRadius (by dsimp only [middleRadius]; linarith)
  have hholderSubset : ball point localRadius ⊆ ball point holderRadius :=
    ball_subset_ball (min_le_left _ _)
  have hmiddleSubset : ball point localRadius ⊆ ball center middleRadius := by
    apply ball_subset_ball'
    have hlocalLe : localRadius ≤ (middleRadius - dist point center) / 2 := min_le_right _ _
    linarith
  have hdomainSubset : ball point localRadius ⊆ ball center radius :=
    hmiddleSubset.trans (ball_subset_ball hmiddleOuter.le)
  let localGraph := localGraphRestriction isOpen_ball.measurableSet (ball point localRadius) graph
  have hlocalGraph := localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
    hdomainSubset graph hgraph
  have hcomponents := localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet
    hdomainSubset graph
  have hfirstLocal (direction : Fin 3) : ContinuousOn (first direction) (ball point localRadius) :=
    (hfirst direction).mono hholderSubset
  have hfirstLocalAE (direction : Fin 3) : first direction =ᵐ[volume.restrict (ball point localRadius)]
      localGraph direction.succ :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hholderSubset (hfirstAE direction))
      (hcomponents direction.succ).symm
  have hgradientSix := chart.jang_gradient_memLp_six data center radius middleRadius
    (hinnerRadius.trans hmiddle) hmiddleOuter htarget viscosity hviscosity graph hgraph forcing hequation
  have hcomponentSix (direction : Fin 3) : MemLp (localGraph direction.succ) 6
      (volume.restrict (ball point localRadius)) := by
    have hraw := (hgradientSix.eval_piLp direction).mono_measure
      (Measure.restrict_mono hmiddleSubset le_rfl)
    have hvectorAE := ae_restrict_of_ae_restrict_of_subset hdomainSubset
      (vectorOfClasses_ae (fun index => graph index.succ))
    have hvalue : (fun other => vectorOfClasses (fun index => graph index.succ) other direction)
        =ᵐ[volume.restrict (ball point localRadius)] fun other => localGraph direction.succ other := by
      filter_upwards [hvectorAE, hcomponents direction.succ] with other hvector hcomponent
      have hentry : vectorOfClasses (fun index => graph index.succ) other direction =
          graph direction.succ other := by
        simpa only [PiLp.toLp_apply] using congrArg (fun vector : SpatialPoint => vector direction) hvector
      exact hentry.trans hcomponent.symm
    exact hraw.ae_eq hvalue
  obtain ⟨representative, hC1, hvalueAE, hderivative⟩ :=
    exists_C1_representative_of_continuous_weak_gradient point hlocalRadius
      localGraph hlocalGraph first hfirstLocal hfirstLocalAE hcomponentSix
  have hpartial (direction : Fin 3) (other : SpatialPoint) (hother : other ∈ ball point localRadius) :
      partialD direction representative other = first direction other := by
    change fderiv ℝ representative other (EuclideanSpace.single direction 1) = _
    rw [(hderivative other hother).fderiv, gradCLM_apply_single]
  refine ⟨localRadius, hlocalRadius, hdomainSubset, representative, hC1,
    Filter.EventuallyEq.trans hvalueAE (hcomponents 0), ?_, ?_⟩
  · intro direction
    have hclassicalAE : (fun other => partialD direction representative other)
        =ᵐ[volume.restrict (ball point localRadius)] first direction :=
      (ae_restrict_mem isOpen_ball.measurableSet).mono fun other hother => hpartial direction other hother
    exact Filter.EventuallyEq.trans hclassicalAE
      (ae_restrict_of_ae_restrict_of_subset hholderSubset (hfirstAE direction))
  · intro direction
    refine ⟨exponent direction, hexponent direction, constant direction, hconstant direction, ?_⟩
    intro x hx y hy
    rw [hpartial direction y hy, hpartial direction x hx]
    exact hfirstHolder direction x (hholderSubset hx) y (hholderSubset hy)

end

end JSPPenrose.SmoothCoordinateChart
