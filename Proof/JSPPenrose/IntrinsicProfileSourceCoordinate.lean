module

public import JSPPenrose.IntrinsicProfileSource
public import JSPPenrose.IntrinsicProfileTestFlux
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences
public import JSPPenrose.CoupledCoordinateFrame

/-! The completed intrinsic source has the original coordinate formula. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance profileSourceCoordinateMeasurableSpace : MeasurableSpace M := borel M
local instance profileSourceCoordinateBorelSpace : BorelSpace M := ⟨rfl⟩

def profileCoordinateSource (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (point vector : SpatialPoint) : ℝ :=
  let frame := positiveMatrixFrame ((chart.metricInCoordinates data point)⁻¹)
  profileTensorSource scale hscale (fun _ : Unit => prescribed (chart.chart.symm point))
    (fun _ => frameTensor (CoordinateInitialData.matrixForm (chart.tensorInCoordinates data point)) frame)
    (fun _ => frame (gradient (prescribed ∘ chart.chart.symm) point)) () (frame vector)

theorem metricProfileSource_eq_density_profileCoordinateSource
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (point vector : SpatialPoint) :
    metricProfileSource scale hscale
      (fun location => positiveMatrixFrame ((chart.metricInCoordinates data location)⁻¹))
      (chart.volumeDensity data) (prescribed ∘ chart.chart.symm)
      (fun location => CoordinateInitialData.matrixForm (chart.tensorInCoordinates data location))
      (gradient (prescribed ∘ chart.chart.symm)) point vector =
        chart.volumeDensity data point * chart.profileCoordinateSource data scale hscale prescribed point vector := rfl

theorem profileCoordinateSource_continuous (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (point : SpatialPoint) :
    Continuous (chart.profileCoordinateSource data scale hscale prescribed point) := by
  let frame := positiveMatrixFrame ((chart.metricInCoordinates data point)⁻¹)
  have hsource := profileTensorSource_continuous scale hscale
    (fun _ : Unit => prescribed (chart.chart.symm point)) continuous_const
    (fun _ : Unit => frameTensor (CoordinateInitialData.matrixForm (chart.tensorInCoordinates data point)) frame)
    continuous_const (fun _ : Unit => frame (gradient (prescribed ∘ chart.chart.symm) point)) continuous_const
  let embed (v : SpatialPoint) : Unit × SpatialPoint := ((), frame v)
  have he : Continuous embed := continuous_const.prodMk frame.continuous
  convert hsource.comp he using 1
  funext v
  rfl

theorem profileSourceField_eq_coordinate (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (prescribed scalar : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hprescribed : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) prescribed (chart.chart.symm point))
    (hscalar : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) scalar (chart.chart.symm point)) :
    data.profileSourceField scale hscale prescribed scalar (chart.chart.symm point) =
      chart.profileCoordinateSource data scale hscale prescribed point
        (gradient (scalar ∘ chart.chart.symm) point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let matrix := (chart.metricInCoordinates data point)⁻¹
  let frame := positiveMatrixFrame matrix
  let vector := gradient (scalar ∘ chart.chart.symm) point
  let prescribedVector := gradient (prescribed ∘ chart.chart.symm) point
  let geometricVector := data.gradient scalar (chart.chart.symm point)
  let geometricPrescribed := data.gradient prescribed (chart.chart.symm point)
  let tensor := CoordinateInitialData.matrixForm (chart.tensorInCoordinates data point)
  have hpositive : matrix.PosDef := (chart.metricInCoordinates_posDef data hpoint).inv
  have hnorm : ‖geometricVector‖ ^ 2 = ‖frame vector‖ ^ 2 := by
    rw [positiveMatrixFrame_norm_sq matrix hpositive.posSemidef]
    have h := chart.gradientNorm_sq_eq_coordinate_inner_at data scalar hpoint hscalar
    rw [data.tangentNorm_eq_bundle_norm, real_inner_comm] at h
    exact h
  have hheight : CoupledWarp.profileHeight scale hscale
      (prescribed (chart.chart.symm point), geometricVector) =
      CoupledWarp.profileHeight scale hscale (prescribed (chart.chart.symm point), frame vector) := by
    apply CoupledWarp.profileHeight_unique scale hscale
    rw [← hnorm]
    exact CoupledWarp.profileHeight_equation scale hscale
      (prescribed (chart.chart.symm point), geometricVector)
  have hframe (slope : SpatialPoint) : frame (frame slope) = Elliptic.matrixCLM matrix slope := by
    exact congrArg (fun linear : SpatialPoint →L[ℝ] SpatialPoint => linear slope)
      (positiveMatrixFrame_square matrix hpositive.posSemidef)
  have hpair : inner ℝ geometricPrescribed geometricVector = inner ℝ (frame prescribedVector) (frame vector) := by
    calc
      _ = inner ℝ geometricVector geometricPrescribed := real_inner_comm _ _
      _ = inner ℝ (Elliptic.matrixCLM matrix vector) prescribedVector :=
        chart.gradient_pairing_coordinates_at data scalar prescribed hpoint hscalar hprescribed
      _ = inner ℝ prescribedVector (Elliptic.matrixCLM matrix vector) := real_inner_comm _ _
      _ = inner ℝ prescribedVector (frame.adjoint (frame vector)) := by
        rw [show frame.adjoint = frame from positiveMatrixFrame_selfadjoint matrix, hframe]
      _ = _ := frame.adjoint_inner_right prescribedVector (frame vector)
  have hcomponent (index : SpatialIndex) :
      coordinateGradient (chart.metricInCoordinates data) (scalar ∘ chart.chart.symm) point index =
        Elliptic.matrixCLM matrix vector index := by
    simp only [matrix, vector, coordinateGradient, Elliptic.matrixCLM_apply, gradient_coordinate_apply]
  have htensor : data.secondFundamentalForm (chart.chart.symm point) geometricVector geometricVector =
      tensor (frame (frame vector)) (frame (frame vector)) := by
    simp only [hframe]
    simp only [geometricVector, chart.gradient_eq_coordinates_at data scalar hpoint hscalar,
      map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum, tensor, CoordinateInitialData.matrixForm_apply]
    simp_rw [hcomponent]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    rw [data.tensor_symmetric (chart.chart.symm point)
      (chart.coordinateVector second (chart.chart.symm point)) (chart.coordinateVector first (chart.chart.symm point))]
    rw [show data.secondFundamentalForm (chart.chart.symm point)
      (chart.coordinateVector first (chart.chart.symm point))
      (chart.coordinateVector second (chart.chart.symm point)) =
        chart.tensorInCoordinates data point first second by
      simp only [tensorInCoordinates, chart.coordinateVector_in_chart first hpoint,
        chart.coordinateVector_in_chart second hpoint]]
    ring
  have htrace : MetricContraction.trace (data.secondFundamentalForm (chart.chart.symm point)) =
      MetricContraction.trace (frameTensor tensor frame) := by
    rw [frameTensor_matrixForm_trace matrix _ hpositive.posSemidef]
    have h := chart.intrinsicTrace_eq_coordinates data data.secondFundamentalForm hpoint
    simpa only [SmoothInitialData.intrinsicTrace, tensorComponents_secondFundamentalForm,
      tensorTrace, matrix] using h
  have hweight : fluxWeight (profileLapse scale)
      (CoupledWarp.profileHeight scale hscale (prescribed (chart.chart.symm point), frame vector)) geometricVector =
      fluxWeight (profileLapse scale)
        (CoupledWarp.profileHeight scale hscale (prescribed (chart.chart.symm point), frame vector)) (frame vector) := by
    simp only [fluxWeight, heightDenominator, hnorm]
  have hresponse : heightResponse (profileLapse scale)
      (CoupledWarp.profileHeight scale hscale (prescribed (chart.chart.symm point), frame vector)) geometricVector =
      heightResponse (profileLapse scale)
        (CoupledWarp.profileHeight scale hscale (prescribed (chart.chart.symm point), frame vector)) (frame vector) := by
    simp only [heightResponse, heightFraction, heightDenominator, hnorm]
  have haxial : axialCoefficient (profileLapse scale)
      (CoupledWarp.profileHeight scale hscale (prescribed (chart.chart.symm point), frame vector)) geometricVector =
      axialCoefficient (profileLapse scale)
        (CoupledWarp.profileHeight scale hscale (prescribed (chart.chart.symm point), frame vector)) (frame vector) := by
    simp only [axialCoefficient, heightDenominator, hnorm, hresponse]
  change profileTensorSource scale hscale (fun _ : Unit => prescribed (chart.chart.symm point))
      (fun _ => data.secondFundamentalForm (chart.chart.symm point))
      (fun _ => geometricPrescribed) () geometricVector =
    profileTensorSource scale hscale (fun _ : Unit => prescribed (chart.chart.symm point))
      (fun _ => frameTensor tensor frame) (fun _ => frame prescribedVector) () (frame vector)
  unfold profileTensorSource coupledTensorTrace
  simp only [hheight, normalizedSlope, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, frameTensor_apply]
  rw [hweight, hresponse, haxial, hpair, htrace, htensor]


theorem profileSource_coordinate_ae
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ prescribed)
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
    (fun point => ManifoldMixedGraph.IntrinsicH1.profileSource data hcompact scale hscale prescribed hprescribed function
      (chart.chart.symm point)) =ᵐ[volume.restrict (ball base radius)] fun point =>
        chart.profileCoordinateSource data scale hscale prescribed point
          (ManifoldMixedGraph.coordinateGradientMap (ball base radius) (localGraph function) point) := by
  classical
  let region := ball base radius
  let gradientMap := (ManifoldMixedGraph.coordinateGradientMap region).comp localGraph
  let sourceMap := fun value : ManifoldMixedGraph.IntrinsicH1 data domain hcompact =>
    ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
      (ManifoldMixedGraph.IntrinsicH1.profileSource data hcompact scale hscale prescribed hprescribed value)
  have hsourceContinuous : Continuous sourceMap :=
    (ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination).continuous.comp
      (ManifoldMixedGraph.IntrinsicH1.profileSource_continuous data hcompact scale hscale prescribed hprescribed)
  have hclosed : IsClosed {value : ManifoldMixedGraph.IntrinsicH1 data domain hcompact |
      (sourceMap value : SpatialPoint → ℝ) =ᵐ[volume.restrict region] fun point =>
        chart.profileCoordinateSource data scale hscale prescribed point (gradientMap value point)} := by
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
          chart.profileCoordinateSource data scale hscale prescribed point
            (gradientMap (sequence (indices (further index))) point) :=
      ae_all_iff.mpr (fun index => hsequence (indices (further index)))
    filter_upwards [hgradientAE, hsourceAE, hidentities,
      ae_restrict_mem isOpen_ball.measurableSet] with point hgradientPoint hsourcePoint hidentity hpoint
    have hformulaLimit :=
      ((chart.profileCoordinateSource_continuous data scale hscale prescribed point).tendsto
        (gradientMap limit point)).comp (hgradientPoint.comp hfurther.tendsto_atTop)
    exact tendsto_nhds_unique hsourcePoint
      (hformulaLimit.congr (fun index => (hidentity index).symm))
  have hidentity : (sourceMap function : SpatialPoint → ℝ) =ᵐ[volume.restrict region] fun point =>
      chart.profileCoordinateSource data scale hscale prescribed point (gradientMap function point) := by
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
          ManifoldMixedGraph.EnergyGenerator.profileSource data hcompact scale hscale prescribed hprescribed generator (inverse point) := by
      dsimp only [sourceMap]
      rw [ManifoldMixedGraph.IntrinsicH1.profileSource_coe]
      exact ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination _
    have hgeneratorSource := hquasi.ae_eq_comp
      (ManifoldMixedGraph.EnergyGenerator.profileSource_ae data hcompact scale hscale prescribed hprescribed generator)
    filter_upwards [hsource, hgeneratorSource, hgradient, ae_restrict_mem isOpen_ball.measurableSet]
      with point hsourcePoint hgeneratorPoint hgradientPoint hpoint
    have hinsidePoint : chart.chart.symm point ∈ closure domain :=
      subset_closure (hinside (mem_image_of_mem _ hpoint))
    change ManifoldMixedGraph.EnergyGenerator.profileSource data hcompact scale hscale prescribed hprescribed generator (inverse point) =
      (closure domain).indicator
        (data.profileSourceField scale hscale prescribed scalar)
        (inverse point) at hgeneratorPoint
    rw [hinverseEq hpoint] at hsourcePoint hgeneratorPoint
    rw [hsourcePoint, hgeneratorPoint, indicator_of_mem hinsidePoint, hgradientPoint]
    exact chart.profileSourceField_eq_coordinate data scale hscale prescribed scalar (htarget hpoint)
      (hprescribed.mdifferentiableAt (by simp)) (hscalar.mdifferentiableAt (by simp))

  have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound
    hdomination (ManifoldMixedGraph.IntrinsicH1.profileSource data hcompact scale hscale prescribed hprescribed function)
  filter_upwards [hidentity, hpullback, ae_restrict_mem isOpen_ball.measurableSet]
    with point hidentityPoint hpullbackPoint hpoint
  change sourceMap function point = _ at hpullbackPoint
  rw [hinverseEq hpoint] at hpullbackPoint
  exact hpullbackPoint.symm.trans hidentityPoint
end

end JSPPenrose.SmoothCoordinateChart
