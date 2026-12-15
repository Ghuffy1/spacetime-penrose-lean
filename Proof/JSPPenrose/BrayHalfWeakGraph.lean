import JSPPenrose.BrayHalfEllipticSmooth
import JSPPenrose.IntrinsicInteriorSmoothness

/-! Local form of the weak Schrödinger equation with a smooth potential. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Spectrum
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open InteriorSobolevAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Function TopologicalSpace
open scoped Manifold
open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {f g u q s : M → ℝ}

local instance BrayHalfWeakGraphMeas : MeasurableSpace M := borel M
local instance BrayHalfWeakGraphBorel : BorelSpace M := ⟨rfl⟩


def WeakEquation (D : SmoothInitialData M) (hcompact : IsCompact (closure (univ : Set M)))
    (q s : M → ℝ) (U : IntrinsicH1 D univ hcompact) : Prop :=
  ∃ V S : Lp ℝ 2 D.volume,
    (∀ᵐ x ∂D.volume, V x = q x * IntrinsicH1.valueMap D hcompact U x) ∧
    (∀ᵐ x ∂D.volume, S x = s x) ∧
    ∀ T : IntrinsicH1 D univ hcompact, IntrinsicH1.dirichletForm D hcompact U T +
      inner ℝ V (IntrinsicH1.valueMap D hcompact T) =
      inner ℝ S (IntrinsicH1.valueMap D hcompact T)

theorem weak_graph
    (data : SmoothInitialData M) (hcompact : IsCompact (closure (univ : Set M)))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (base : SpatialPoint) (radius : ℝ) 
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data univ hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ value, localGraph value ∈ W12 (ball base radius))
    (hvalue : ∀ value, (localGraph value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm)
    (function : IntrinsicH1 data univ hcompact)
    (hequation : WeakEquation data hcompact q s function) :
    LocalWeakSol (ball base radius) (weightedInverseMetric (chart.metricInCoordinates data))
      (fun _ _ => 0) (fun z => chart.volumeDensity data z * q (chart.chart.symm z))
      (fun z => chart.volumeDensity data z * s (chart.chart.symm z))
      (localGraph function 0) (fun direction => localGraph function direction.succ) := by
  let region := ball base radius
  let compact := closedBall base radius
  let measure := volume.restrict region
  let density := chart.volumeDensity data
  let matrix := weightedInverseMetric (chart.metricInCoordinates data)
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hclosed : IsCompact compact := isCompact_closedBall base radius
  have hmatrixContinuous : ContinuousOn matrix compact := by
    intro point hpoint
    exact (weightedInverseMetric_contDiffAt
      (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
      (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos).continuousAt.continuousWithinAt
  intro test htest hsupport htestRegion
  have htestSmooth : ContDiff ℝ ∞ test := htest
  have htestDomain := subset_univ (chart.chart.symm '' tsupport test)
  let testGenerator : EnergyGenerator data univ hcompact :=
    chart.coordinateTestGenerator test htestSmooth hsupport
      (htestRegion.trans (ball_subset_closedBall.trans htarget)) htestDomain
  obtain ⟨V,S,hV,hS,heq⟩ := hequation
  have hvariational := heq (testGenerator : IntrinsicH1 data univ hcompact)
  have hform := IntrinsicH1.dirichletForm_coordinateTest data hcompact chart hinterior
    base radius htarget inverse hinverse hinverseEq measureBound hmeasureBound hdomination
    localGraph hgraph hvalue test htestSmooth hsupport htestRegion htestDomain function
  have hterm (row column : SpatialIndex) : IntegrableOn
      (fun point => matrix point row column * localGraph function row.succ point * partialD column test point)
      region volume := by
    have hentry : ContinuousOn (fun point => matrix point row column) compact :=
      (tensorEntryMap row column).continuous.comp_continuousOn hmatrixContinuous
    have hpartial : Continuous (partialD column test) :=
      htest.continuous_partialD (by simp) column
    have hmultiplier : MemLp (fun point => matrix point row column * partialD column test point)
        2 measure :=
      WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed ball_subset_closedBall
        (hentry.mul hpartial.continuousOn) 2
    have hproduct := (Lp.memLp (localGraph function row.succ)).integrable_mul hmultiplier
    apply hproduct.congr
    exact Eventually.of_forall fun point => by
      change localGraph function row.succ point *
        (matrix point row column * partialD column test point) =
          matrix point row column * localGraph function row.succ point * partialD column test point
      ring
  have hprincipalPointwise : (fun point => density point *
      inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
        (coordinateGradientMap region (localGraph function) point)) (gradient test point))
      =ᵐ[measure] fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        matrix point row column * localGraph function row.succ point * partialD column test point := by
    filter_upwards [coordinateGradientMap_ae region (localGraph function), ae_restrict_mem hregion]
      with point hvector hpoint
    have hvectorEntry (row : SpatialIndex) :
        coordinateGradientMap region (localGraph function) point row = localGraph function row.succ point := by
      exact congrArg (fun vector : SpatialPoint => vector row) hvector
    have hsymmetry (row column : SpatialIndex) :
        (chart.metricInCoordinates data point)⁻¹ column row =
          (chart.metricInCoordinates data point)⁻¹ row column := by
      simpa only [star_trivial] using
        (Matrix.posDef_inv_iff.mpr (chart.metricInCoordinates_posDef data
          (htarget (ball_subset_closedBall hpoint)))).isHermitian.apply row column
    simp only [PiLp.inner_apply, Real.inner_apply, coordinatePrincipal,
      Elliptic.matrixCLM_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    change density point * ((chart.metricInCoordinates data point)⁻¹ column row *
      coordinateGradientMap region (localGraph function) point row * gradient test point column) =
        density point * (chart.metricInCoordinates data point)⁻¹ row column *
          localGraph function row.succ point * partialD column test point
    rw [hsymmetry, hvectorEntry, gradient_coordinate_apply]
    simp only [partialD, partialDerivative, spatialDirection]
    ring
  have hprincipalIntegral : (∫ point in region, density point *
      inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
        (coordinateGradientMap region (localGraph function) point)) (gradient test point)) =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex, ∫ point in region,
        matrix point row column * localGraph function row.succ point * partialD column test point := by
    calc
      _ = ∫ point in region, ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          matrix point row column * localGraph function row.succ point * partialD column test point :=
        integral_congr_ae hprincipalPointwise
      _ = _ := by
        rw [integral_finsetSum _ (fun row _ => integrable_finsetSum _ (fun column _ => hterm row column))]
        apply Finset.sum_congr rfl
        intro row _
        exact integral_finsetSum _ (fun column _ => hterm row column)

  have hpot := chart.source_inner_coordinateTest data hcompact hinterior base radius htarget V test
    htestSmooth hsupport htestRegion htestDomain
  have hsrc := chart.source_inner_coordinateTest data hcompact hinterior base radius htarget S test
    htestSmooth hsupport htestRegion htestDomain
  have hquasi : QuasiMeasurePreserving inverse measure data.volume :=
    ⟨hinverse.aemeasurable,Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hpot' : inner ℝ V (IntrinsicH1.valueMap data hcompact testGenerator) =
      ∫ z in region, density z * q (chart.chart.symm z) * localGraph function 0 z * test z := by
    apply hpot.trans
    apply integral_congr_ae
    filter_upwards [hquasi.ae hV,hvalue function,ae_restrict_mem hregion] with z hv hg hz
    rw [hinverseEq hz] at hv
    rw [hv,hg,mul_assoc (density z) (q _)]
    rfl
  have hsrc' : inner ℝ S (IntrinsicH1.valueMap data hcompact testGenerator) =
      ∫ z in region, density z * s (chart.chart.symm z) * test z := by
    apply hsrc.trans
    apply integral_congr_ae
    filter_upwards [hquasi.ae hS,ae_restrict_mem hregion] with z hs hz
    rw [hinverseEq hz] at hs
    rw [hs]
  rw [hpot',hsrc',hform,hprincipalIntegral] at hvariational
  simpa only [zero_mul,integral_zero,Finset.sum_const_zero,add_zero] using hvariational

end JSPPenrose.BrayHalf.Spectrum
