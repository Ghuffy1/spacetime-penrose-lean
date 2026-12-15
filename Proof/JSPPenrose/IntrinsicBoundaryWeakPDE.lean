module

public import JSPPenrose.IntrinsicBoundarySourceTest
public import JSPPenrose.IntrinsicBoundaryTestForm
public import EllipticPdes.Embedding.GagliardoNirenberg
public import EllipticPdes.Extension.Basic

/-!
The actual intrinsic variational equation gives the Neumann weak identity
on a boundary-coordinate half-ball. Test functions have compact support
in the full Euclidean ball and may have nonzero values on its flat face.
The coefficient is the actual density-weighted inverse metric and the
source is the completed regularized source with the one-sided lift.

The source and form transports are proved in the preceding boundary
modules. Integrable L2 products justify the finite sum exchanges here.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicBoundaryPDE

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal
  RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicBoundaryPDEMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicBoundaryPDEBorelSpace : BorelSpace M := ⟨rfl⟩

def coordinateSource (data : SmoothInitialData M) (patch : BoundaryScalarPatch data)
    {region : Set SpatialPoint} (graph : H1amb region)
    (drift regularizer forcing lift : M → ℝ) : SpatialPoint → ℝ :=
  fun point => Real.sqrt (patch.regularityMetric point).det *
    (drift (patch.coordinates.parametrization point) * RegularizedNorm.metricValue
      (coordinatePrincipal patch.regularityMetric point)
      (coordinateGradientMap region graph point +
        gradientWithin (lift ∘ patch.coordinates.parametrization)
          (closedUpperHalfSpace (0 : SpatialIndex)) point)
      (regularizer (patch.coordinates.parametrization point)) +
        forcing (patch.coordinates.parametrization point))

theorem neumann_weak_identity_of_variational_equation
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (patch : BoundaryScalarPatch data) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hradius : 0 < radius) (hradiusPatch : radius < patch.radius)
    (hinside : ∀ point ∈ ball patch.base radius ∩ range (𝓡∂ 3),
      patch.coordinates.parametrization point ∈ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse patch.coordinates.parametrization
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (hgraph : ∀ value, localGraph value ∈ W12
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (hvalue : ∀ value, (localGraph value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
        (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ patch.coordinates.parametrization)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift hregularizer hforcing hlift function) (IntrinsicH1.valueMap data hcompact test)) :
    MemLp (coordinateSource data patch (localGraph function) drift regularizer forcing lift) 2
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ∧
    ∀ test : SpatialPoint → ℝ, IsTest (ball patch.base radius) test →
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
          weightedInverseMetric patch.regularityMetric point row column *
            localGraph function row.succ point * partialD column test point) =
        ∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
          coordinateSource data patch (localGraph function) drift regularizer forcing lift point *
            test point := by
  let region := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let measure := volume.restrict region
  let density := fun point => Real.sqrt (patch.regularityMetric point).det
  let matrix := weightedInverseMetric patch.regularityMetric
  let source := IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
    hdrift hregularizer hforcing hlift function
  have hopen : IsOpen region := isOpen_openUpperHalfBall 0 patch.base radius
  have hregion : MeasurableSet region := hopen.measurableSet
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point (0 : SpatialIndex)
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  have hclosed : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  obtain ⟨hmetricSmooth, hmetricPositive⟩ := patch.regularityMetric_smooth_and_positive hradiusPatch.le
  have hmatrixContinuous : ContinuousOn matrix compact :=
    fun point hpoint => ((weightedInverseMetric_contDiffWithinAt (hmetricSmooth point hpoint)
      (hmetricPositive point hpoint).det_pos).continuousWithinAt).mono inter_subset_right
  have hinsideClosure : ∀ point ∈ region, patch.coordinates.parametrization point ∈ closure domain := by
    intro point hpoint
    apply subset_closure
    apply hinside point
    refine ⟨hpoint.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  obtain ⟨localSource, _hsourceContinuous, hsourceIdentity, hsourceFormula⟩ :=
    IntrinsicH1.exists_boundary_regularized_source_identity data hcompact patch radius hradius
      hradiusPatch hinsideClosure inverse hinverse hinverseEq measureBound hmeasureBound hdomination
      localGraph hgraph hvalue drift regularizer forcing lift hdrift hregularizer hforcing hlift
  have hformula : (localSource function : SpatialPoint → ℝ) =ᵐ[measure] fun point =>
      drift (patch.coordinates.parametrization point) * RegularizedNorm.metricValue
        (coordinatePrincipal patch.regularityMetric point)
        (coordinateGradientMap region (localGraph function) point +
          gradientWithin (lift ∘ patch.coordinates.parametrization)
            (closedUpperHalfSpace (0 : SpatialIndex)) point)
        (regularizer (patch.coordinates.parametrization point)) +
          forcing (patch.coordinates.parametrization point) := hsourceFormula function
  have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound
    hmeasureBound hdomination source
  have hsourcePointwise : (fun point => source (patch.coordinates.parametrization point))
      =ᵐ[measure] (localSource function : SpatialPoint → ℝ) := by
    filter_upwards [hpullback, ae_restrict_mem hregion] with point hpull hpoint
    change ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
      (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift function) point = source (inverse point) at hpull
    rw [hsourceIdentity function] at hpull
    rw [hinverseEq hpoint] at hpull
    exact hpull.symm
  have hsourceLp : MemLp (coordinateSource data patch (localGraph function)
      drift regularizer forcing lift) 2 measure := by
    have hproduct := patch.memLp_weighted_source_boundary_pullback radius hradiusPatch.le
      inverse hinverse hinverseEq measureBound hmeasureBound hdomination source
    apply hproduct.ae_eq
    filter_upwards [hsourcePointwise, hformula] with point hsourceAt hformulaAt
    change density point * source (patch.coordinates.parametrization point) = density point * _
    rw [hsourceAt, hformulaAt]
  refine ⟨hsourceLp, ?_⟩
  intro test htest
  have htestSmooth : ContDiff ℝ ∞ test := htest.1
  have htestDomain : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact hinside point ⟨htest.2.2 hpoint.1, hpoint.2⟩
  let testGenerator : EnergyGenerator data domain hcompact :=
    patch.boundaryTestGenerator test htestSmooth htest.2.1
      (htest.2.2.trans (ball_subset_ball hradiusPatch.le)) htestDomain
  have hvariational := hequation (testGenerator : IntrinsicH1 data domain hcompact)
  have hform := IntrinsicH1.dirichletForm_boundaryTest data hcompact patch endChart radius hradius
    hradiusPatch.le inverse hinverse hinverseEq measureBound hmeasureBound hdomination
    localGraph hgraph hvalue test htestSmooth htest.2.1 htest.2.2 htestDomain function
  have hsourceTest := patch.source_inner_boundaryTest endChart hcompact radius hradiusPatch.le
    source test htestSmooth htest.2.1 htest.2.2 htestDomain
  have hvariationalIntegral :
      (∫ point in region, density point *
        inner ℝ (coordinatePrincipal patch.regularityMetric point
          (coordinateGradientMap region (localGraph function) point)) (gradient test point)) =
        ∫ point in region, density point * source (patch.coordinates.parametrization point) * test point :=
    hform.symm.trans (hvariational.trans hsourceTest)
  have hsourceIntegral :
      (∫ point in region, density point * source (patch.coordinates.parametrization point) * test point) =
        ∫ point in region, coordinateSource data patch (localGraph function)
          drift regularizer forcing lift point * test point := by
    apply integral_congr_ae
    filter_upwards [hsourcePointwise, hformula] with point hsourceAt hformulaAt
    change density point * source (patch.coordinates.parametrization point) * test point =
      density point * _ * test point
    rw [hsourceAt, hformulaAt]
  have hterm (row column : SpatialIndex) : IntegrableOn
      (fun point => matrix point row column * localGraph function row.succ point * partialD column test point)
      region volume := by
    have hentry : ContinuousOn (fun point => matrix point row column) compact :=
      (tensorEntryMap row column).continuous.comp_continuousOn hmatrixContinuous
    have hpartial : Continuous (partialD column test) :=
      htestSmooth.continuous_partialD (by simp) column
    have hmultiplier : MemLp (fun point => matrix point row column * partialD column test point)
        2 measure :=
      WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed hsubset
        (hentry.mul hpartial.continuousOn) 2
    have hproduct := (Lp.memLp (localGraph function row.succ)).integrable_mul hmultiplier
    apply hproduct.congr
    exact Eventually.of_forall fun point => by
      change localGraph function row.succ point *
        (matrix point row column * partialD column test point) =
          matrix point row column * localGraph function row.succ point * partialD column test point
      ring
  have hprincipalPointwise : (fun point => density point *
      inner ℝ (coordinatePrincipal patch.regularityMetric point
        (coordinateGradientMap region (localGraph function) point)) (gradient test point))
      =ᵐ[measure] fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        matrix point row column * localGraph function row.succ point * partialD column test point := by
    filter_upwards [coordinateGradientMap_ae region (localGraph function), ae_restrict_mem hregion]
      with point hvector hpoint
    have hvectorEntry (row : SpatialIndex) :
        coordinateGradientMap region (localGraph function) point row = localGraph function row.succ point := by
      exact congrArg (fun vector : SpatialPoint => vector row) hvector
    have hsymmetry (row column : SpatialIndex) :
        (patch.regularityMetric point)⁻¹ column row = (patch.regularityMetric point)⁻¹ row column := by
      simpa only [star_trivial] using
        (Matrix.posDef_inv_iff.mpr (hmetricPositive point (hsubset hpoint))).isHermitian.apply row column
    simp only [PiLp.inner_apply, Real.inner_apply, coordinatePrincipal,
      Elliptic.matrixCLM_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    change density point * ((patch.regularityMetric point)⁻¹ column row *
      coordinateGradientMap region (localGraph function) point row * gradient test point column) =
        density point * (patch.regularityMetric point)⁻¹ row column *
          localGraph function row.succ point * partialD column test point
    rw [hsymmetry, hvectorEntry, gradient_coordinate_apply]
    simp only [partialD, partialDerivative, spatialDirection]
    ring
  have hprincipalIntegral :
      (∫ point in region, density point * inner ℝ (coordinatePrincipal patch.regularityMetric point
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
  exact hprincipalIntegral.symm.trans (hvariationalIntegral.trans hsourceIntegral)

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicBoundaryPDE
