module

public import JSPPenrose.IntrinsicJangTestFlux
public import JSPPenrose.IntrinsicLocalSourceTest
public import JSPPenrose.ViscousJangExistence

/-!
The actual positive-viscosity intrinsic weak solution satisfies its
coordinate divergence equation. The forcing is the determinant density
times the same completed global source and capillarity term.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance viscousLocalMeasurableSpace : MeasurableSpace M := borel M
local instance viscousLocalBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_local_viscous_source_equation
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' ball base radius ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (viscosity : ℝ) (function : IntrinsicH1 data domain hcompact) (source : Lp ℝ 2 data.volume)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      jangFluxFunctional data hcompact function test + viscosity * dirichletForm data hcompact function test =
        inner ℝ source (valueMap data hcompact test)) :
    ∃ forcing : L2D (ball base radius),
      (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        (fun point => chart.volumeDensity data point * source (chart.chart.symm point)) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
        (∫ point in ball base radius,
          inner ℝ (chart.jangCoordinateFlux data viscosity point
            (coordinateGradientMap (ball base radius) (localGraph function) point)) (gradient test point)) =
          ∫ point in ball base radius, forcing point * test point := by
  let region := ball base radius
  let compact := closedBall base radius
  let pullback := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination source
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hdensityContinuous : ContinuousOn (chart.volumeDensity data) compact :=
    (chart.volumeDensity_continuousOn data).mono htarget
  obtain ⟨densityBound, hdensityBound⟩ := (isCompact_closedBall base radius).exists_bound_of_continuousOn hdensityContinuous
  have hdensityMeasurable : AEStronglyMeasurable (chart.volumeDensity data) (volume.restrict region) :=
    (hdensityContinuous.mono ball_subset_closedBall).aestronglyMeasurable hregion
  have hforcing : MemLp (fun point => chart.volumeDensity data point * pullback point) 2
      (volume.restrict region) := by
    apply (Lp.memLp pullback).of_le_mul (c := densityBound)
      (hdensityMeasurable.mul (Lp.memLp pullback).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    have h := hdensityBound point (ball_subset_closedBall hpoint)
    rw [Real.norm_eq_abs] at h
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  let forcing := hforcing.toLp (fun point => chart.volumeDensity data point * pullback point)
  have hforcingAE : (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      (fun point => chart.volumeDensity data point * source (chart.chart.symm point)) := by
    filter_upwards [hforcing.coeFn_toLp,
      ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination source,
      ae_restrict_mem hregion] with point hforcingPoint hpullback hpoint
    change forcing point = _
    rw [hforcingPoint, hpullback, hinverseEq hpoint]
  refine ⟨forcing, hforcingAE, ?_⟩
  intro test htest
  have htestDomain : chart.chart.symm '' tsupport test ⊆ domain :=
    (image_mono htest.2.2).trans hinside
  let testGenerator : EnergyGenerator data domain hcompact := chart.coordinateTestGenerator test htest.1 htest.2.1
    (htest.2.2.trans (ball_subset_closedBall.trans htarget)) htestDomain
  have h := hequation testGenerator
  change jangFluxFunctional data hcompact function
      ((show EnergyGenerator data domain hcompact from chart.coordinateTestGenerator test htest.1 htest.2.1
        (htest.2.2.trans (ball_subset_closedBall.trans htarget)) htestDomain) : IntrinsicH1 data domain hcompact) +
    viscosity * dirichletForm data hcompact function
      ((show EnergyGenerator data domain hcompact from chart.coordinateTestGenerator test htest.1 htest.2.1
        (htest.2.2.trans (ball_subset_closedBall.trans htarget)) htestDomain) : IntrinsicH1 data domain hcompact) =
    inner ℝ source (valueMap data hcompact
      ((show EnergyGenerator data domain hcompact from chart.coordinateTestGenerator test htest.1 htest.2.1
        (htest.2.2.trans (ball_subset_closedBall.trans htarget)) htestDomain) : IntrinsicH1 data domain hcompact)) at h
  rw [viscousFlux_coordinateTest data hcompact chart hinterior base radius hradius htarget
    inverse hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue
    viscosity test htest.1 htest.2.1 htest.2.2 htestDomain function,
    chart.source_inner_coordinateTest data hcompact hinterior base radius htarget source
      test htest.1 htest.2.1 htest.2.2 htestDomain] at h
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [hforcingAE] with point hpoint
  rw [hpoint]

theorem exists_local_viscous_jang_equation
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' ball base radius ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (viscosity parameter : ℝ) (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      jangFluxFunctional data hcompact function test + viscosity * dirichletForm data hcompact function test +
        parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          -inner ℝ (jangTensorSource data hcompact function) (valueMap data hcompact test)) :
    ∃ forcing : L2D (ball base radius),
      (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        (fun point => chart.volumeDensity data point *
          (-jangTensorSource data hcompact function (chart.chart.symm point) -
            parameter * valueMap data hcompact function (chart.chart.symm point))) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
        (∫ point in ball base radius,
          inner ℝ (chart.jangCoordinateFlux data viscosity point
            (coordinateGradientMap (ball base radius) (localGraph function) point)) (gradient test point)) =
          ∫ point in ball base radius, forcing point * test point := by
  let source : Lp ℝ 2 data.volume := -jangTensorSource data hcompact function -
    parameter • valueMap data hcompact function
  have hsourceEquation (test : IntrinsicH1 data domain hcompact) :
      jangFluxFunctional data hcompact function test + viscosity * dirichletForm data hcompact function test =
        inner ℝ source (valueMap data hcompact test) := by
    dsimp only [source]
    rw [inner_sub_left, inner_neg_left, real_inner_smul_left]
    linarith [hequation test]
  obtain ⟨forcing, hforcing, hlocal⟩ := exists_local_viscous_source_equation data hcompact chart hinterior
    base radius hradius htarget hinside inverse hinverse hinverseEq measureBound hmeasureBound hdomination
    localGraph hgraph hvalue viscosity function source hsourceEquation
  refine ⟨forcing, ?_, hlocal⟩
  have hsource : (source : M → ℝ) =ᵐ[data.volume]
      (fun point => -jangTensorSource data hcompact function point - parameter * valueMap data hcompact function point) := by
    filter_upwards [Lp.coeFn_sub (-jangTensorSource data hcompact function)
      (parameter • valueMap data hcompact function),
      Lp.coeFn_neg (jangTensorSource data hcompact function),
      Lp.coeFn_smul parameter (valueMap data hcompact function)] with point hsub hneg hsmul
    change source point = _
    simp only [source, hsub, Pi.sub_apply, hneg, Pi.neg_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hquasi : QuasiMeasurePreserving inverse (volume.restrict (ball base radius)) data.volume :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hpullback := hquasi.ae_eq_comp hsource
  filter_upwards [hforcing, hpullback, ae_restrict_mem isOpen_ball.measurableSet]
    with point hforcingPoint hsourcePoint hpoint
  have hsourceAt : source (inverse point) =
      -jangTensorSource data hcompact function (inverse point) -
        parameter * valueMap data hcompact function (inverse point) := hsourcePoint
  rw [hinverseEq hpoint] at hsourceAt
  rw [hforcingPoint, hsourceAt]

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
