module

public import JSPPenrose.IntrinsicJangTestFlux
public import JSPPenrose.ViscousJangSource
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences

/-!
The completed intrinsic Jang tensor source has its actual pointwise
coordinate formula on every interior chart ball. The proof passes the
generator identity through a closed relation in the two local L2 spaces.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance jangSourceIdentityMeasurableSpace : MeasurableSpace M := borel M
local instance jangSourceIdentityBorelSpace : BorelSpace M := ⟨rfl⟩

def jangCoordinateTensorSource (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (point vector : SpatialPoint) : ℝ :=
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data) point
  tensorTrace (chart.metricInCoordinates data) (chart.tensorInCoordinates data) point -
    inner ℝ (Elliptic.matrixCLM (chart.tensorInCoordinates data point) (coefficient vector))
      (coefficient vector) / (1 + inner ℝ (coefficient vector) vector)

theorem jangCoordinateTensorSource_continuous (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    Continuous (chart.jangCoordinateTensorSource data point) := by
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data) point
  have hdenominator : ∀ vector : SpatialPoint,
      1 + inner ℝ (coefficient vector) vector ≠ 0 := by
    intro vector
    by_cases hzero : vector = 0
    · simpa only [hzero, map_zero, inner_zero_left, add_zero] using (one_ne_zero : (1 : ℝ) ≠ 0)
    · have hpositive := coordinatePrincipal_positive (chart.metricInCoordinates_posDef data hpoint)
        vector hzero
      change 0 < inner ℝ (coefficient vector) vector at hpositive
      linarith
  have hlinear : Continuous (fun vector =>
      Elliptic.matrixCLM (chart.tensorInCoordinates data point) (coefficient vector)) :=
    (Elliptic.matrixCLM (chart.tensorInCoordinates data point)).continuous.comp coefficient.continuous
  exact continuous_const.sub ((hlinear.inner coefficient.continuous).div
    (continuous_const.add (coefficient.continuous.inner continuous_id)) hdenominator)

theorem graphTrace_gradient_eq_jangCoordinateTensorSource
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scalar : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hscalar : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) scalar (chart.chart.symm point)) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    Jang.graphTrace (data.secondFundamentalForm (chart.chart.symm point))
      (data.gradient scalar (chart.chart.symm point)) =
        chart.jangCoordinateTensorSource data point (gradient (scalar ∘ chart.chart.symm) point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let vector := gradient (scalar ∘ chart.chart.symm) point
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data) point
  have hcomponent (index : SpatialIndex) :
      coordinateGradient (chart.metricInCoordinates data) (scalar ∘ chart.chart.symm) point index =
        coefficient vector index := by
    simp only [coefficient, vector, coordinateGradient, coordinatePrincipal,
      Elliptic.matrixCLM_apply, gradient_coordinate_apply]
  have hentry (first second : SpatialIndex) :
      data.secondFundamentalForm (chart.chart.symm point)
        (chart.coordinateVector first (chart.chart.symm point))
        (chart.coordinateVector second (chart.chart.symm point)) =
          chart.tensorInCoordinates data point first second := by
    simp only [tensorInCoordinates, chart.coordinateVector_in_chart first hpoint,
      chart.coordinateVector_in_chart second hpoint]
  have hpair : data.secondFundamentalForm (chart.chart.symm point)
      (data.gradient scalar (chart.chart.symm point)) (data.gradient scalar (chart.chart.symm point)) =
      inner ℝ (Elliptic.matrixCLM (chart.tensorInCoordinates data point) (coefficient vector))
        (coefficient vector) := by
    simp only [chart.gradient_eq_coordinates_at data scalar hpoint hscalar]
    simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    simp_rw [hcomponent, hentry]
    simp only [PiLp.inner_apply, Real.inner_apply, Elliptic.matrixCLM_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    rw [← hentry second first, data.tensor_symmetric, hentry first second]
    ring
  have htrace := chart.intrinsicTrace_eq_coordinates data data.secondFundamentalForm hpoint
  rw [tensorComponents_secondFundamentalForm] at htrace
  have hnorm := chart.gradientNorm_sq_eq_coordinate_inner_at data scalar hpoint hscalar
  rw [Jang.graphTrace, Jang.graphWeight_sq]
  change data.intrinsicTrace data.secondFundamentalForm (chart.chart.symm point) -
      data.secondFundamentalForm (chart.chart.symm point)
        (data.gradient scalar (chart.chart.symm point)) (data.gradient scalar (chart.chart.symm point)) /
        (1 + data.tangentNorm (chart.chart.symm point) (data.gradient scalar (chart.chart.symm point)) ^ 2) =
    tensorTrace (chart.metricInCoordinates data) (chart.tensorInCoordinates data) point -
      inner ℝ (Elliptic.matrixCLM (chart.tensorInCoordinates data point) (coefficient vector))
        (coefficient vector) / (1 + inner ℝ (coefficient vector) vector)
  rw [htrace, hpair, hnorm]

theorem jangTensorSource_coordinate_ae
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (base : SpatialPoint) (radius : ℝ)
    (htarget : ball base radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' ball base radius ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : ManifoldMixedGraph.IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (function : ManifoldMixedGraph.IntrinsicH1 data domain hcompact) :
    (fun point => ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function
      (chart.chart.symm point)) =ᵐ[volume.restrict (ball base radius)] fun point =>
        chart.jangCoordinateTensorSource data point
          (ManifoldMixedGraph.coordinateGradientMap (ball base radius) (localGraph function) point) := by
  classical
  let region := ball base radius
  let gradientMap := (ManifoldMixedGraph.coordinateGradientMap region).comp localGraph
  let sourceMap := fun value : ManifoldMixedGraph.IntrinsicH1 data domain hcompact =>
    ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
      (ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact value)
  have hsourceContinuous : Continuous sourceMap :=
    (ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination).continuous.comp
      (ManifoldMixedGraph.IntrinsicH1.jangTensorSource_continuous data hcompact)
  have hclosed : IsClosed {value : ManifoldMixedGraph.IntrinsicH1 data domain hcompact |
      (sourceMap value : SpatialPoint → ℝ) =ᵐ[volume.restrict region] fun point =>
        chart.jangCoordinateTensorSource data point (gradientMap value point)} := by
    apply IsSeqClosed.isClosed
    intro sequence limit hsequence hlimit
    have hgradientLimit : Tendsto (fun index => gradientMap (sequence index)) atTop
        (𝓝 (gradientMap limit)) := (gradientMap.continuous.tendsto limit).comp hlimit
    obtain ⟨indices, hindices, hgradientAE⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hgradientLimit).exists_seq_tendsto_ae
    have hsourceLimit : Tendsto (fun index => sourceMap (sequence (indices index))) atTop
        (𝓝 (sourceMap limit)) :=
      (hsourceContinuous.tendsto limit).comp (hlimit.comp hindices.tendsto_atTop)
    obtain ⟨further, hfurther, hsourceAE⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hsourceLimit).exists_seq_tendsto_ae
    have hidentities : ∀ᵐ point ∂volume.restrict region, ∀ index : ℕ,
        sourceMap (sequence (indices (further index))) point =
          chart.jangCoordinateTensorSource data point
            (gradientMap (sequence (indices (further index))) point) :=
      ae_all_iff.mpr (fun index => hsequence (indices (further index)))
    filter_upwards [hgradientAE, hsourceAE, hidentities,
      ae_restrict_mem isOpen_ball.measurableSet] with point hgradientPoint hsourcePoint hidentity hpoint
    have hformulaLimit :=
      ((chart.jangCoordinateTensorSource_continuous data (htarget hpoint)).tendsto
        (gradientMap limit point)).comp (hgradientPoint.comp hfurther.tendsto_atTop)
    exact tendsto_nhds_unique hsourcePoint
      (hformulaLimit.congr (fun index => (hidentity index).symm))
  have hidentity : (sourceMap function : SpatialPoint → ℝ) =ᵐ[volume.restrict region] fun point =>
      chart.jangCoordinateTensorSource data point (gradientMap function point) := by
    refine UniformSpace.Completion.induction_on function hclosed ?_
    intro generator
    let scalar : M → ℝ := ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator
    have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
      (ManifoldMixedGraph.EnergyGenerator.toSmooth data hcompact generator).property.1
    have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
      ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
    have hpullvalue := hquasi.ae_eq_comp
      (ManifoldMixedGraph.EnergyGenerator.valueLp_ae data hcompact generator)
    have hlocalValue := hvalue (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)
    rw [ManifoldMixedGraph.IntrinsicH1.valueMap_coe] at hlocalValue
    have hscalarValue : (localGraph (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact) 0 :
        SpatialPoint → ℝ) =ᵐ[volume.restrict region] scalar ∘ chart.chart.symm := by
      filter_upwards [hlocalValue, hpullvalue, ae_restrict_mem isOpen_ball.measurableSet]
        with point hlocal hglobal hpoint
      rw [hlocal]
      change ManifoldMixedGraph.EnergyGenerator.valueLp data hcompact generator (chart.chart.symm point) = _
      have hglobal' : ManifoldMixedGraph.EnergyGenerator.valueLp data hcompact generator (inverse point) =
          scalar (inverse point) := hglobal
      rwa [hinverseEq hpoint] at hglobal'
    have hcoordinate : ContDiffOn ℝ 1 (scalar ∘ chart.chart.symm) region := by
      intro point hpoint
      exact ((chart.scalar_contDiffAt scalar hscalar (htarget hpoint)).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffWithinAt
    have hpartials := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 isOpen_ball
      (localGraph (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)) (hgraph _) _
      hcoordinate hscalarValue
    have hgradient : (gradientMap (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact) :
        SpatialPoint → SpatialPoint) =ᵐ[volume.restrict region] gradient (scalar ∘ chart.chart.symm) := by
      filter_upwards [ManifoldMixedGraph.coordinateGradientMap_ae region
        (localGraph (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)),
        ae_all_iff.mpr hpartials] with point hvector hpartial
      change ManifoldMixedGraph.coordinateGradientMap region
        (localGraph (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)) point = _
      rw [hvector]
      ext direction
      exact (hpartial direction).trans (gradient_coordinate_apply _ _ direction).symm
    have hsource : (sourceMap (generator : ManifoldMixedGraph.IntrinsicH1 data domain hcompact) :
        SpatialPoint → ℝ) =ᵐ[volume.restrict region] fun point =>
          ManifoldMixedGraph.EnergyGenerator.jangTensorSource data hcompact generator (inverse point) := by
      dsimp only [sourceMap]
      rw [ManifoldMixedGraph.IntrinsicH1.jangTensorSource_coe]
      exact ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination _
    have hgeneratorSource := hquasi.ae_eq_comp
      (ManifoldMixedGraph.EnergyGenerator.jangTensorSource_ae data hcompact generator)
    filter_upwards [hsource, hgeneratorSource, hgradient, ae_restrict_mem isOpen_ball.measurableSet]
      with point hsourcePoint hgeneratorPoint hgradientPoint hpoint
    have hinsidePoint : chart.chart.symm point ∈ closure domain :=
      subset_closure (hinside (mem_image_of_mem _ hpoint))
    change ManifoldMixedGraph.EnergyGenerator.jangTensorSource data hcompact generator (inverse point) =
      (closure domain).indicator
        (ManifoldMixedGraph.EnergyGenerator.jangTensorSourceFunction data hcompact generator)
        (inverse point) at hgeneratorPoint
    rw [hinverseEq hpoint] at hsourcePoint hgeneratorPoint
    rw [hsourcePoint, hgeneratorPoint, indicator_of_mem hinsidePoint, hgradientPoint]
    exact chart.graphTrace_gradient_eq_jangCoordinateTensorSource data scalar (htarget hpoint)
      (hscalar.mdifferentiableAt (by simp))

  have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound
    hdomination (ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function)
  filter_upwards [hidentity, hpullback, ae_restrict_mem isOpen_ball.measurableSet]
    with point hidentityPoint hpullbackPoint hpoint
  change sourceMap function point = _ at hpullbackPoint
  rw [hinverseEq hpoint] at hpullbackPoint
  exact hpullbackPoint.symm.trans hidentityPoint
end

end JSPPenrose.SmoothCoordinateChart
