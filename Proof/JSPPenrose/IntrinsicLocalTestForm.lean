module

public import JSPPenrose.IntrinsicLocalSourceIdentity
public import JSPPenrose.CoordinateTestPairing

/-!
The completed intrinsic Dirichlet form tested against an actual smooth
coordinate test. The local gradient comes from a bounded weak H1 graph.
Its generator representatives are identified by weak derivative uniqueness.
The coordinate functional is continuous because its fixed test vector is L2.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance localTestFormMeasurableSpace : MeasurableSpace M := borel M
local instance localTestFormBorelSpace : BorelSpace M := ⟨rfl⟩

theorem IntrinsicH1.dirichletForm_coordinateTest
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (base : SpatialPoint) (radius : ℝ)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestBall : tsupport test ⊆ ball base radius)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain)
    (function : IntrinsicH1 data domain hcompact) :
    IntrinsicH1.dirichletForm data hcompact function
      ((show EnergyGenerator data domain hcompact from
          chart.coordinateTestGenerator test htest hsupport
            (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain) :
              IntrinsicH1 data domain hcompact) =
      ∫ point in ball base radius, chart.volumeDensity data point *
        inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
          (coordinateGradientMap (ball base radius) (localGraph function) point))
          (gradient test point) := by
  let region := ball base radius
  let compact := closedBall base radius
  let measure := volume.restrict region
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  let density := chart.volumeDensity data
  let testVector := fun point => density point • coefficient point (gradient test point)
  let testGenerator : EnergyGenerator data domain hcompact :=
    chart.coordinateTestGenerator test htest hsupport
      (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain
  let gradientMap := (coordinateGradientMap region).comp localGraph
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hsubset : region ⊆ compact := ball_subset_closedBall
  have hclosed : IsCompact compact := isCompact_closedBall base radius
  have hcoefficientContinuous : ContinuousOn coefficient compact := by
    have hinv : ContinuousOn (fun point => (chart.metricInCoordinates data point)⁻¹) compact := by
      intro point hpoint
      exact (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
        (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
    have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact hmatrix.comp_continuousOn hinv
  have hgradientContinuous : Continuous (gradient test) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ test point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
      (htest.continuous_fderiv (by simp))
  have htestVectorContinuous : ContinuousOn testVector compact :=
    ((chart.volumeDensity_continuousOn data).mono htarget).smul
      (hcoefficientContinuous.clm_apply hgradientContinuous.continuousOn)
  have htestVectorLp : MemLp testVector 2 measure :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed hsubset htestVectorContinuous 2
  let testClass := htestVectorLp.toLp testVector
  let coordinateForm := fun value : IntrinsicH1 data domain hcompact =>
    inner ℝ testClass (gradientMap value)
  have hcoordinateContinuous : Continuous coordinateForm :=
    continuous_const.inner gradientMap.continuous
  have hformula (value : IntrinsicH1 data domain hcompact) :
      coordinateForm value = ∫ point in region, density point *
        inner ℝ (coefficient point (gradientMap value point)) (gradient test point) := by
    change inner ℝ testClass (gradientMap value) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [htestVectorLp.coeFn_toLp, ae_restrict_mem hregion] with point htestPoint hpoint
    rw [htestPoint]
    change inner ℝ (density point • coefficient point (gradient test point))
      (gradientMap value point) = _
    rw [real_inner_smul_left]
    have hsymm : (coefficient point : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric :=
      coordinatePrincipal_symmetric (chart.metricInCoordinates_posDef data (htarget (hsubset hpoint)))
    have hpair : inner ℝ (coefficient point (gradient test point)) (gradientMap value point) =
        inner ℝ (gradient test point) (coefficient point (gradientMap value point)) :=
      hsymm (gradient test point) (gradientMap value point)
    have hcomm : inner ℝ (gradient test point) (coefficient point (gradientMap value point)) =
        inner ℝ (coefficient point (gradientMap value point)) (gradient test point) :=
      real_inner_comm _ _
    exact congrArg (fun scalar : ℝ => density point * scalar) (hpair.trans hcomm)
  have hformEquality (value : IntrinsicH1 data domain hcompact) :
      IntrinsicH1.dirichletForm data hcompact value testGenerator = coordinateForm value := by
    refine UniformSpace.Completion.induction_on value
      (isClosed_eq (by fun_prop) hcoordinateContinuous) ?_
    intro generator
    let scalar : M → ℝ := EnergyGenerator.toSmooth data hcompact generator
    have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
      (EnergyGenerator.toSmooth data hcompact generator).property.1
    have hquasi : QuasiMeasurePreserving inverse measure data.volume :=
      ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
    have hpullvalue := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
    have hlocalvalue := hvalue (generator : IntrinsicH1 data domain hcompact)
    rw [IntrinsicH1.valueMap_coe] at hlocalvalue
    have hscalarValue : (localGraph (generator : IntrinsicH1 data domain hcompact) 0 : SpatialPoint → ℝ)
        =ᵐ[measure] scalar ∘ chart.chart.symm := by
      filter_upwards [hlocalvalue, hpullvalue, ae_restrict_mem hregion] with point hlocal hglobal hpoint
      rw [hlocal]
      change EnergyGenerator.valueLp data hcompact generator (chart.chart.symm point) = _
      have hglobal' : EnergyGenerator.valueLp data hcompact generator (inverse point) =
          scalar (inverse point) := hglobal
      rwa [hinverseEq hpoint] at hglobal'
    have hcoordinate : ContDiffOn ℝ 1 (scalar ∘ chart.chart.symm) region := by
      intro point hpoint
      exact ((chart.scalar_contDiffAt scalar hscalar (htarget (hsubset hpoint))).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffWithinAt
    have hpartials := coordinate_partials_eq_of_mem_W12 isOpen_ball
      (localGraph (generator : IntrinsicH1 data domain hcompact)) (hgraph _) _ hcoordinate hscalarValue
    have hgradient : (gradientMap (generator : IntrinsicH1 data domain hcompact) :
        SpatialPoint → SpatialPoint) =ᵐ[measure] gradient (scalar ∘ chart.chart.symm) := by
      filter_upwards [coordinateGradientMap_ae region (localGraph (generator : IntrinsicH1 data domain hcompact)),
        ae_all_iff.mpr hpartials] with point hvector hpartial
      change (coordinateGradientMap region
        (localGraph (generator : IntrinsicH1 data domain hcompact)) : SpatialPoint → SpatialPoint) point = _
      rw [hvector]
      ext direction
      exact (hpartial direction).trans (gradient_coordinate_apply _ _ direction).symm
    rw [chart.generator_dirichletForm_coordinateTest data hcompact hinterior generator test htest hsupport
      (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain, hformula]
    calc
      (∫ point in chart.chart.target, density point *
          inner ℝ (coefficient point (gradient (scalar ∘ chart.chart.symm) point)) (gradient test point)) =
        ∫ point in region, density point *
          inner ℝ (coefficient point (gradient (scalar ∘ chart.chart.symm) point)) (gradient test point) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero chart.chart.open_target.measurableSet
          (ball_subset_closedBall.trans htarget)
        intro point hpoint
        have houtside : point ∉ tsupport test := fun h => hpoint.2 (htestBall h)
        have hzero : gradient test point = 0 := by
          unfold gradient
          rw [fderiv_of_notMem_tsupport ℝ houtside, map_zero]
        rw [hzero, inner_zero_right, mul_zero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hgradient] with point hpoint
        rw [hpoint]
  exact (hformEquality function).trans (hformula function)

end JSPPenrose.ManifoldMixedGraph
