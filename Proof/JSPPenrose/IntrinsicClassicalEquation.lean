module

public import JSPPenrose.CoordinateRepresentativeAE
public import JSPPenrose.IntrinsicDomainSmoothness
public import JSPPenrose.IntrinsicH1CoordinatePartials
public import JSPPenrose.ClassicalEquationOfWeak
public import JSPPenrose.LocalScalarComparison

/-!
The completed intrinsic variational equation determines the pointwise
equation of its smooth representative at every interior point. Coordinate
weak derivatives are identified by uniqueness before applying the
classical-equation theorem. Adding the prescribed lift cancels its
Laplacian when the variational forcing includes that correction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicClassicalEquationMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicClassicalEquationBorelSpace : BorelSpace M := ⟨rfl⟩

theorem coordinate_equation_of_completed_graph
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (htarget : region ⊆ chart.chart.target)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (hweak : LocalWeakSol region (weightedInverseMetric (chart.metricInCoordinates data))
      (fun _ _ => 0) (fun _ => 0) (coordinateSource chart data graph drift regularizer forcing lift)
      (graph 0) (fun direction => graph direction.succ))
    (representative : SpatialPoint → ℝ) (hC2 : ContDiffOn ℝ 2 representative region)
    (hvalue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] representative) :
    (∀ direction, (graph direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] partialD direction representative) ∧
    ∀ point ∈ region,
      -coordinateLaplacian (chart.metricInCoordinates data) representative point =
        drift (chart.chart.symm point) * RegularizedNorm.metricValue
          (coordinatePrincipal (chart.metricInCoordinates data) point)
          (gradient representative point + gradient (lift ∘ chart.chart.symm) point)
          (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) := by
  let metric := chart.metricInCoordinates data
  let source := fun point => drift (chart.chart.symm point) *
    RegularizedNorm.metricValue (coordinatePrincipal metric point)
      (gradient representative point + gradient (lift ∘ chart.chart.symm) point)
      (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point)
  have hgradient := coordinate_partials_eq_of_mem_W12 hregion graph hgraph representative
    (hC2.of_le (by norm_num)) hvalue
  have hvector : (coordinateGradientMap region graph : SpatialPoint → SpatialPoint)
      =ᵐ[volume.restrict region] gradient representative := by
    filter_upwards [coordinateGradientMap_ae region graph, ae_all_iff.mpr hgradient]
      with point hmap hpoint
    rw [hmap]
    ext direction
    exact (hpoint direction).trans (gradient_coordinate_apply representative point direction).symm
  have hsource : coordinateSource chart data graph drift regularizer forcing lift
      =ᵐ[volume.restrict region] fun point => chart.volumeDensity data point * source point := by
    filter_upwards [hvector] with point hpoint
    change chart.volumeDensity data point *
      (drift (chart.chart.symm point) * RegularizedNorm.metricValue (coordinatePrincipal metric point)
        (coordinateGradientMap region graph point + gradient (lift ∘ chart.chart.symm) point)
        (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point)) = _
    rw [hpoint]
  have hrepresentativeWeak : LocalWeakSol region (weightedInverseMetric metric)
      (fun _ _ => 0) (fun _ => 0)
      (fun point => chart.volumeDensity data point * source point)
      representative (fun direction => partialD direction representative) := by
    intro test htest hsupport hsubset
    have hprincipal (row column : SpatialIndex) :
        (∫ point in region, weightedInverseMetric metric point row column *
          graph row.succ point * partialD column test point) =
        ∫ point in region, weightedInverseMetric metric point row column *
          partialD row representative point * partialD column test point := by
      apply integral_congr_ae
      filter_upwards [hgradient row] with point hpoint
      rw [hpoint]
    have hforcingIntegral :
        (∫ point in region, coordinateSource chart data graph drift regularizer forcing lift point * test point) =
        ∫ point in region, (chart.volumeDensity data point * source point) * test point := by
      apply integral_congr_ae
      filter_upwards [hsource] with point hpoint
      rw [hpoint]
    have h := hweak test htest hsupport hsubset
    simp only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero] at h ⊢
    change (∑ row, ∑ column, ∫ point in region,
      weightedInverseMetric metric point row column *
        graph row.succ point * partialD column test point) =
      ∫ point in region,
        coordinateSource chart data graph drift regularizer forcing lift point * test point at h
    simpa only [hprincipal, hforcingIntegral] using h
  have hmetric : ContDiffOn ℝ ∞ metric region := fun point hpoint =>
    (chart.metricInCoordinates_contDiffAt data (htarget hpoint)).contDiffWithinAt
  have hcoordinateScalar (function : M → ℝ) (hfunction : Continuous function) :
      ContinuousOn (function ∘ chart.chart.symm) region :=
    hfunction.continuousOn.comp (chart.chart.continuousOn_symm.mono htarget) (fun _ _ => mem_univ _)
  have hgradientContinuous : ContinuousOn (gradient representative) region :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hC2.continuousOn_fderiv_of_isOpen hregion (by norm_num))
  have hshiftContinuous : ContinuousOn (gradient (lift ∘ chart.chart.symm)) region := by
    intro point hpoint
    have hscalar := chart.scalar_contDiffAt lift hlift (htarget hpoint)
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp
      (hscalar.continuousAt_fderiv (by simp))).continuousWithinAt
  have hinverseContinuous : ContinuousOn (fun point => (metric point)⁻¹) region := by
    intro point hpoint
    exact (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
      (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
  have hcoefficientContinuous : ContinuousOn (coordinatePrincipal metric) region :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hinverseContinuous
  have hvectorContinuous := hgradientContinuous.add hshiftContinuous
  have hquadraticContinuous : ContinuousOn (fun point =>
      ⟪coordinatePrincipal metric point
        (gradient representative point + gradient (lift ∘ chart.chart.symm) point),
        gradient representative point + gradient (lift ∘ chart.chart.symm) point⟫) region :=
    (hcoefficientContinuous.clm_apply hvectorContinuous).inner hvectorContinuous
  have hsourceContinuous : ContinuousOn source region :=
    ((hcoordinateScalar drift hdrift).mul
      ((hquadraticContinuous.add ((hcoordinateScalar regularizer hregularizer).pow 2)).sqrt)).add
        (hcoordinateScalar forcing hforcing)
  exact ⟨hgradient, coordinate_equation_of_localWeakSol hregion metric representative source
    hmetric (chart.metricInCoordinates_symmetric data)
    (fun point hp => (chart.metricInCoordinates_posDef data (htarget hp)).det_pos)
    hC2 hsourceContinuous hrepresentativeWeak⟩

theorem classical_equation_of_smooth_variational_representative
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift hregularizer hforcing hlift function) (IntrinsicH1.valueMap data hcompact test))
    (representative : M → ℝ)
    (hC2 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative domain)
    (hvalue : representative =ᵐ[data.volume.restrict domain]
      (IntrinsicH1.valueMap data hcompact function : M → ℝ)) :
    ∀ point ∈ domain, (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian representative point =
        data.regularizedLaplacianSource (fun other => representative other + lift other)
          drift regularizer forcing point := by
  intro point hpoint hinterior
  let chart := interiorSmoothCoordinateChart point
  let base := chart.chart point
  obtain ⟨radius, hradius, htarget, hinside, localGraph, hgraph, hgraphValue, hweak, _hsourceLp⟩ :=
    exists_interior_localWeakSol_of_variational_equation data hopen hcompact point hpoint hinterior
      drift regularizer forcing lift hdrift hregularizer hforcing hlift function hequation
  have htargetBall : ball base radius ⊆ chart.chart.target := ball_subset_closedBall.trans htarget
  have hinsideBall : ∀ coordinate ∈ ball base radius, chart.chart.symm coordinate ∈ domain :=
    fun coordinate hcoordinate => hinside coordinate (ball_subset_closedBall hcoordinate)
  have hcoordinateValue : representative ∘ chart.chart.symm
      =ᵐ[volume.restrict (ball base radius)]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm :=
    chart.intrinsic_ae_eq_in_coordinates data
      (fun coordinate hcoordinate => interiorEuclideanChart_source_subset_interior _ hcoordinate)
      hopen.measurableSet isOpen_ball.measurableSet htargetBall hinsideBall hvalue
  have hintrinsicC2 (coordinate : SpatialPoint) (hcoordinate : coordinate ∈ ball base radius) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative (chart.chart.symm coordinate) :=
    hC2.contMDiffAt (hopen.mem_nhds (hinsideBall coordinate hcoordinate))
  have hcoordinateC2 : ContDiffOn ℝ 2 (representative ∘ chart.chart.symm) (ball base radius) := by
    intro coordinate hcoordinate
    have hinverse : ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 2 chart.chart.symm coordinate :=
      (chart.inverse_smooth.contMDiffAt
        (chart.chart.open_target.mem_nhds (htargetBall hcoordinate))).of_le (by norm_num)
    exact ((hintrinsicC2 coordinate hcoordinate).comp coordinate hinverse).contDiffAt.contDiffWithinAt
  have hgraphRepresentative : (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] representative ∘ chart.chart.symm :=
    (hgraphValue function).trans hcoordinateValue.symm
  have hcoordinateEquation := (coordinate_equation_of_completed_graph chart data isOpen_ball
    htargetBall drift regularizer forcing lift hdrift hregularizer hforcing hlift
    (localGraph function) (hgraph function) hweak
    (representative ∘ chart.chart.symm) hcoordinateC2 hgraphRepresentative).2
  have hbase : base ∈ ball base radius := mem_ball_self hradius
  have hbaseTarget := htargetBall hbase
  have hrepresentativeAt := hintrinsicC2 base hbase
  have hliftAt : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 lift (chart.chart.symm base) :=
    (hlift.contMDiffAt (x := chart.chart.symm base)).of_le (by norm_num)
  let total : M → ℝ := fun other => representative other + lift other
  have htotalAt : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 total (chart.chart.symm base) :=
    hrepresentativeAt.add hliftAt
  have hgradientTotal : gradient (total ∘ chart.chart.symm) base =
      gradient (representative ∘ chart.chart.symm) base + gradient (lift ∘ chart.chart.symm) base := by
    change (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ ((representative ∘ chart.chart.symm) + (lift ∘ chart.chart.symm)) base) =
      (InnerProductSpace.toDual ℝ SpatialPoint).symm
          (fderiv ℝ (representative ∘ chart.chart.symm) base) +
        (InnerProductSpace.toDual ℝ SpatialPoint).symm
          (fderiv ℝ (lift ∘ chart.chart.symm) base)
    rw [fderiv_add ((hcoordinateC2.contDiffAt (isOpen_ball.mem_nhds hbase)).differentiableAt
        (by norm_num)) ((chart.scalar_contDiffAt lift hlift hbaseTarget).differentiableAt (by simp)),
      map_add]
  have hnorm := chart.gradientNorm_sq_eq_coordinate_inner_at data total hbaseTarget
    (htotalAt.mdifferentiableAt (by norm_num))
  have hsource : data.regularizedLaplacianSource total drift regularizer forcing (chart.chart.symm base) =
      drift (chart.chart.symm base) * RegularizedNorm.metricValue
        (coordinatePrincipal (chart.metricInCoordinates data) base)
        (gradient (representative ∘ chart.chart.symm) base + gradient (lift ∘ chart.chart.symm) base)
        (regularizer (chart.chart.symm base)) + forcing (chart.chart.symm base) := by
    unfold SmoothInitialData.regularizedLaplacianSource SmoothInitialData.regularizedGradientNorm
      RegularizedNorm.metricValue
    rw [hnorm, hgradientTotal]
  have hlaplacian := chart.laplacian_eq_coordinates_of_contMDiffAt_two data representative
    hbaseTarget hrepresentativeAt
  have h := hcoordinateEquation base hbase
  rw [← hlaplacian, ← hsource] at h
  have hcenter : chart.chart.symm base = point :=
    chart.chart.left_inv (mem_interiorSmoothCoordinateChart_source hinterior)
  simpa only [hcenter] using h

theorem total_classical_equation_of_smooth_variational_representative
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer
          (fun point => forcing point + data.laplacian lift point) lift
          hdrift hregularizer (by
            have hlaplacian : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) :=
              fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))
            exact hforcing.add hlaplacian.continuous)
          hlift function) (IntrinsicH1.valueMap data hcompact test))
    (representative : M → ℝ)
    (hC2 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative domain)
    (hvalue : representative =ᵐ[data.volume.restrict domain]
      (IntrinsicH1.valueMap data hcompact function : M → ℝ)) :
    ∀ point ∈ domain, (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian (fun other => representative other + lift other) point =
        data.regularizedLaplacianSource (fun other => representative other + lift other)
          drift regularizer forcing point := by
  let correctedForcing : M → ℝ := fun point => forcing point + data.laplacian lift point
  have hlaplacianSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) :=
    fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))
  have hcorrectedForcing : Continuous correctedForcing := hforcing.add hlaplacianSmooth.continuous
  have hcorrectionEquation := classical_equation_of_smooth_variational_representative
    data hcompact hopen drift regularizer correctedForcing lift
    hdrift hregularizer hcorrectedForcing hlift function hequation representative hC2 hvalue
  intro point hpoint hinterior
  let total : M → ℝ := fun other => representative other + lift other
  have hrepresentativeAt := hC2.contMDiffAt (hopen.mem_nhds hpoint)
  have hliftAt : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 lift point :=
    (hlift.contMDiffAt (x := point)).of_le (by norm_num)
  have htotalAt : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 total point := hrepresentativeAt.add hliftAt
  have hsubtract : (fun other => total other - lift other) = representative := by
    funext other
    change representative other + lift other - lift other = representative other
    ring
  have hlaplacian := data.laplacian_sub_at total lift point htotalAt hliftAt
  rw [hsubtract] at hlaplacian
  have hsource : data.regularizedLaplacianSource total drift regularizer correctedForcing point =
      data.regularizedLaplacianSource total drift regularizer forcing point + data.laplacian lift point := by
    unfold SmoothInitialData.regularizedLaplacianSource
    change drift point * data.regularizedGradientNorm total regularizer point +
        (forcing point + data.laplacian lift point) =
      (drift point * data.regularizedGradientNorm total regularizer point + forcing point) +
        data.laplacian lift point
    ring
  have h := hcorrectionEquation point hpoint hinterior
  change -data.laplacian representative point =
    data.regularizedLaplacianSource total drift regularizer correctedForcing point at h
  rw [hsource] at h
  change -data.laplacian total point = data.regularizedLaplacianSource total drift regularizer forcing point
  linarith

end JSPPenrose.ManifoldMixedGraph.IntrinsicLocalPDE

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicClassicalExistenceMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicClassicalExistenceBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_smooth_classical_representative_on_open_domain
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain) (endChart : AsymptoticEnd M)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer
          (fun point => forcing point + data.laplacian lift point) lift
          hdrift.continuous hregularizer.continuous (by
            have hlaplacian : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) :=
              fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))
            exact hforcing.continuous.add hlaplacian.continuous)
          hlift function) (IntrinsicH1.valueMap data hcompact test)) :
    ∃ representative : M → ℝ,
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ representative domain ∧
      representative =ᵐ[data.volume.restrict domain]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point => representative point + lift point) domain ∧
      (∀ point : BoundaryPoint M, point.val ∈ domain →
        mvfderiv (I := 𝓡∂ 3) representative point.val (data.boundaryUnitNormal.value point) = 0) ∧
      ∀ point ∈ domain, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (fun other => representative other + lift other) point =
          data.regularizedLaplacianSource (fun other => representative other + lift other)
            drift regularizer forcing point := by
  let correctedForcing : M → ℝ := fun point => forcing point + data.laplacian lift point
  have hcorrectedForcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ correctedForcing :=
    hforcing.add (fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point)))
  obtain ⟨representative, hsmooth, hvalue, hnormal⟩ :=
    exists_smooth_representative_on_open_domain data hcompact hopen endChart
      drift regularizer correctedForcing lift hdrift hregularizer hcorrectedForcing hlift
      hregularizerPositive function hequation
  exact ⟨representative, hsmooth, hvalue, hsmooth.add hlift.contMDiffOn, hnormal,
    IntrinsicLocalPDE.total_classical_equation_of_smooth_variational_representative
      data hcompact hopen drift regularizer forcing lift
      hdrift.continuous hregularizer.continuous hforcing.continuous hlift
      function hequation representative (hsmooth.of_le (by norm_num)) hvalue⟩

end JSPPenrose.ManifoldMixedGraph
