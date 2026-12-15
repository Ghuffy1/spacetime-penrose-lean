module

public import JSPPenrose.IntrinsicBoundaryWeakPDE
public import JSPPenrose.WeakH1EvenExtension
public import JSPPenrose.LocalReflectedWeakSolution
public import JSPPenrose.ShearedScalarCoefficientData
public import EllipticPdes.Regularity.Local.InteriorH2Lip

/-!
An actual intrinsic variational solution gives a reflected weak H1
solution and second weak derivatives near the physical boundary.
The first reflection step uses only the upper weak gradient. The
Neumann weak identity supplies the reflected equation. The actual
sheared metric supplies a uniformly elliptic Lipschitz operator.

All regularity of the unknown in the conclusion is derived from its
intrinsic H1 membership and variational equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicBoundaryPDE

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal
  RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicBoundaryReflectionMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicBoundaryReflectionBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_reflected_H2_of_variational_equation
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
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤
        measureBound • data.volume)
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
    ∃ operator : FullEllipticOp 3,
      Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
      operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
      (∀ point ∈ ball patch.base (radius / 2),
        operator.a point = reflectedMatrix 0 (weightedInverseMetric patch.regularityMetric) point) ∧
      ∃ reflectedGraph : H1amb (ball patch.base (radius / 2)),
        ∃ reflectedSource : L2D (ball patch.base (radius / 2)),
          IsLocalWeakSolution operator (ball patch.base (radius / 2)) reflectedGraph reflectedSource ∧
          ((reflectedGraph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball patch.base (radius / 2))]
            evenExtension 0 (localGraph function 0)) ∧
          (∀ direction : SpatialIndex,
            (reflectedGraph direction.succ : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (ball patch.base (radius / 2))]
                gradientExtension 0 (fun index => localGraph function index.succ) direction) ∧
          ((reflectedSource : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball patch.base (radius / 2))]
            evenExtension 0 (coordinateSource data patch (localGraph function)
              drift regularizer forcing lift)) ∧
          ∃ constant : ℝ, 0 ≤ constant ∧
            ∀ first second : SpatialIndex, ∃ derivative : L2D (closedBall patch.base (radius / 4)),
              HasWeakDerivOn (closedBall patch.base (radius / 4)) first
                (restrictL2 (Ω := closedBall patch.base (radius / 4))
                  (extendL2 isOpen_ball.measurableSet (reflectedGraph second.succ))) derivative ∧
              ‖derivative‖ ≤ constant * (‖reflectedSource‖ + ‖reflectedGraph 0‖) := by
  let upper := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let inner := ball patch.base (radius / 2)
  let graph := localGraph function
  let scalar : SpatialPoint → ℝ := graph 0
  let gradient : SpatialIndex → SpatialPoint → ℝ := fun direction => graph direction.succ
  let source := coordinateSource data patch graph drift regularizer forcing lift
  let matrix := weightedInverseMetric patch.regularityMetric
  have hhalf : 0 < radius / 2 := half_pos hradius
  have hquarter : radius / 4 < radius / 2 := by linarith
  have hhalfRadius : radius / 2 < radius := by linarith
  have hupperOpen : IsOpen upper := isOpen_openUpperHalfBall 0 patch.base radius
  have hupperMeasurable : MeasurableSet upper := hupperOpen.measurableSet
  have hupperCompact : upper ⊆ compact := by
    intro point hpoint
    exact ⟨ball_subset_closedBall hpoint.1, (show 0 < point (0 : SpatialIndex) from hpoint.2).le⟩
  have hcompactSet : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  letI : IsFiniteMeasure (volume.restrict upper) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hupperCompact).trans_lt hcompactSet.measure_lt_top⟩
  obtain ⟨hsource, hneumann⟩ := neumann_weak_identity_of_variational_equation
    data hcompact patch endChart radius hradius hradiusPatch hinside inverse hinverse hinverseEq
    measureBound hmeasureBound hdomination localGraph hgraph hvalue
    drift regularizer forcing lift hdrift hregularizer hforcing hlift function hequation
  have hweak : HasWeakGradOn upper scalar gradient :=
    EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 (hgraph function)
  obtain ⟨hweakReflected, _hinnerValue, hvalueReflected, _hvalueNorm, hderivatives⟩ :=
    evenExtension_H1_on_innerBall_of_weakH1 0 patch.base patch.base_normal radius (radius / 2)
      hhalf hhalfRadius (Lp.memLp (graph 0)) (fun direction => Lp.memLp (graph direction.succ)) hweak
  have hgradientReflected (direction : SpatialIndex) :
      MemLp (gradientExtension 0 gradient direction) 2 (volume.restrict inner) :=
    (hderivatives direction).choose_spec.choose
  have hsourceInner : MemLp source 2
      (volume.restrict (inner ∩ upperHalfSpace (0 : SpatialIndex))) :=
    hsource.mono_measure (Measure.restrict_mono_set volume
      (show inner ∩ upperHalfSpace (0 : SpatialIndex) ⊆ upper from by
        intro point hpoint
        exact ⟨ball_subset_ball hhalfRadius.le hpoint.1, hpoint.2⟩))
  have hsourceReflected : MemLp (evenExtension 0 source) 2 (volume.restrict inner) :=
    memLp_signedExtension_on_ball 0 1 (radius / 2) patch.base patch.base_normal hsourceInner
  obtain ⟨hmetric, hpositive⟩ := patch.regularityMetric_smooth_and_positive hradiusPatch.le
  have hmatrixContinuous : ContinuousOn matrix compact :=
    fun point hpoint => ((weightedInverseMetric_contDiffWithinAt (hmetric point hpoint)
      (hpositive point hpoint).det_pos).continuousWithinAt).mono inter_subset_right
  have hentry (row column : SpatialIndex) : MemLp (fun point => matrix point row column) ⊤
      (volume.restrict upper) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hupperMeasurable hcompactSet hupperCompact
      ((tensorEntryMap row column).continuous.comp_continuousOn hmatrixContinuous) ⊤
  have hfluxL2 (column : SpatialIndex) : MemLp
      (fun point => ∑ row : SpatialIndex, matrix point row column * gradient row point) 2
      (volume.restrict upper) := by
    have hproduct (row : SpatialIndex) :
        MemLp (fun point => matrix point row column * gradient row point) 2
          (volume.restrict upper) := by
      simpa only [gradient, Pi.mul_apply] using! (hentry row column).mul (Lp.memLp (graph row.succ))
    simpa only [Finset.mem_univ, forall_const] using!
      (memLp_finsetSum (μ := volume.restrict upper) (p := (2 : ℝ≥0∞))
        (f := fun row point => matrix point row column * gradient row point)
        (Finset.univ : Finset SpatialIndex) (fun row _ => hproduct row))
  have hfluxIntegrable (column : SpatialIndex) : IntegrableOn
      (fun point => ∑ row : SpatialIndex, matrix point row column * gradient row point) upper volume :=
    (hfluxL2 column).integrable (by norm_num)
  have hsourceIntegrable : IntegrableOn source upper volume := hsource.integrable (by norm_num)
  obtain ⟨_extension, operator, ⟨hoperator⟩, _hglobalPrincipal, htransport, hzeroth,
      _hextension, hlocalPrincipal, _hthirdCoefficients⟩ :=
    BoundaryPoint.exists_sheared_reflected_operator_and_boundary_coefficients patch.center data
      patch.change patch.formula patch.forward_smooth patch.inverse_smooth patch.coefficient_smooth
      patch.maps_halfSpace patch.base patch.base_normal radius hradius.le
      (fun _ hpoint => patch.closedBall_subset_source
        (closedBall_subset_closedBall (hradiusPatch.le.trans patch.radius_le_outerRadius) hpoint.1))
  have hmatrixTranspose : ∀ point ∈ compact,
      transposedWeightedInverseMetric patch.regularityMetric point = matrix point :=
    fun point hpoint => transposedWeightedInverseMetric_eq (hpositive point hpoint)
  have hprincipal : ∀ point ∈ inner, ∀ row column,
      operator.a point row column = reflectedMatrix 0 matrix point row column := by
    intro point hpoint row column
    have hequal : operator.a point =
        reflectedMatrix 0 (transposedWeightedInverseMetric patch.regularityMetric) point := by
      simpa only [BoundaryScalarPatch.regularityMetric, BoundaryScalarPatch.coefficient] using
        hlocalPrincipal point (ball_subset_ball hhalfRadius.le hpoint)
    have hreflection := reflectedMatrix_eq_on_ball_of_upper_eq 0 patch.base patch.base_normal radius
      (transposedWeightedInverseMetric patch.regularityMetric) matrix hmatrixTranspose
      point (ball_subset_ball hhalfRadius.le hpoint)
    exact congrArg (fun coefficient => coefficient row column) (hequal.trans hreflection)
  have hresidual : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ inner →
      (∫ point in upperHalfSpace (0 : SpatialIndex),
        (∑ column : SpatialIndex, (∑ row : SpatialIndex, matrix point row column * gradient row point) *
          partialD column test point) - source point * test point) = 0 := by
    intro test htest hsupport htestInner
    have htestBall : tsupport test ⊆ ball patch.base radius :=
      htestInner.trans (ball_subset_ball hhalfRadius.le)
    have hterm (row column : SpatialIndex) : IntegrableOn
        (fun point => matrix point row column * gradient row point * partialD column test point)
        upper volume := by
      have hcoefficientGradient : MemLp
          (fun point => matrix point row column * gradient row point) 2 (volume.restrict upper) :=
        (hentry row column).mul (Lp.memLp (graph row.succ))
      have hpartial : MemLp (partialD column test) 2 (volume.restrict upper) :=
        (((htest.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hsupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single column 1))).restrict upper
      exact hcoefficientGradient.integrable_mul hpartial
    have hsum : IntegrableOn
        (fun point => ∑ column : SpatialIndex,
          (∑ row : SpatialIndex, matrix point row column * gradient row point) * partialD column test point)
        upper volume := by
      simp_rw [Finset.sum_mul]
      exact integrable_finsetSum _ (fun column _ => integrable_finsetSum _ (fun row _ => hterm row column))
    have htestMem : MemLp test (2 : ℝ≥0∞) (volume.restrict upper) :=
      (htest.continuous.memLp_of_hasCompactSupport hsupport).restrict upper
    have hsourceTest : IntegrableOn (fun point => source point * test point) upper volume :=
      hsource.integrable_mul htestMem
    have hzero : (∫ point in upper,
        (∑ column : SpatialIndex, (∑ row : SpatialIndex, matrix point row column * gradient row point) *
          partialD column test point) - source point * test point) = 0 := by
      rw [integral_sub hsum hsourceTest]
      have hsumIntegral : (∫ point in upper,
          ∑ column : SpatialIndex, (∑ row : SpatialIndex, matrix point row column * gradient row point) *
            partialD column test point) =
          ∑ row : SpatialIndex, ∑ column : SpatialIndex,
            ∫ point in upper, matrix point row column * gradient row point * partialD column test point := by
        simp_rw [Finset.sum_mul]
        calc
          (∫ point in upper, ∑ column : SpatialIndex, ∑ row : SpatialIndex,
              matrix point row column * gradient row point * partialD column test point) =
            ∑ column : SpatialIndex, ∫ point in upper, ∑ row : SpatialIndex,
              matrix point row column * gradient row point * partialD column test point :=
            integral_finsetSum _ (fun column _ => integrable_finsetSum _ (fun row _ => hterm row column))
          _ = ∑ column : SpatialIndex, ∑ row : SpatialIndex, ∫ point in upper,
              matrix point row column * gradient row point * partialD column test point := by
            apply Finset.sum_congr rfl
            intro column _
            exact integral_finsetSum _ (fun row _ => hterm row column)
          _ = _ := Finset.sum_comm
      rw [hsumIntegral]
      exact sub_eq_zero.mpr (hneumann test ⟨htest, hsupport, htestBall⟩)
    have hrestrict : (∫ point in upperHalfSpace (0 : SpatialIndex),
        (∑ column : SpatialIndex, (∑ row : SpatialIndex, matrix point row column * gradient row point) *
          partialD column test point) - source point * test point) =
        ∫ point in upper,
          (∑ column : SpatialIndex, (∑ row : SpatialIndex, matrix point row column * gradient row point) *
            partialD column test point) - source point * test point := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_upperHalfSpace 0)
        inter_subset_right
      intro point hpoint
      have hnot : point ∉ tsupport test := fun hsupportPoint => hpoint.2 ⟨htestBall hsupportPoint, hpoint.1⟩
      have htestZero : test point = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hpartialZero (direction : SpatialIndex) : partialD direction test point = 0 := by
        unfold partialD
        rw [fderiv_of_notMem_tsupport ℝ hnot]
        simp
      simp only [hpartialZero, htestZero, mul_zero, Finset.sum_const_zero, sub_self]
    exact hrestrict.trans hzero
  have hfluxInner (column : SpatialIndex) : IntegrableOn
      (fun point => ∑ row : SpatialIndex, matrix point row column * gradient row point)
      (inner ∩ upperHalfSpace (0 : SpatialIndex)) volume :=
    (hfluxIntegrable column).mono_set
      (fun _ hpoint => ⟨ball_subset_ball hhalfRadius.le hpoint.1, hpoint.2⟩)
  have hreflectedEquation := localWeakSol_reflected_of_local_residual 0 (radius / 2)
    patch.base patch.base_normal matrix gradient scalar source operator hprincipal htransport hzeroth
    hgradientReflected hfluxInner (hsourceIntegrable.mono_set
      (fun _ hpoint => ⟨ball_subset_ball hhalfRadius.le hpoint.1, hpoint.2⟩)) hresidual
  let reflectedGraph : H1amb inner := WithLp.toLp 2
    (Fin.cons (hvalueReflected.toLp (evenExtension 0 scalar)) fun direction =>
      (hgradientReflected direction).toLp (gradientExtension 0 gradient direction))
  let reflectedSource : L2D inner := hsourceReflected.toLp (evenExtension 0 source)
  have hsolution : IsLocalWeakSolution operator inner reflectedGraph reflectedSource :=
    isLocalWeakSolution_of_localWeakSol operator hvalueReflected hgradientReflected
      hsourceReflected hweakReflected hreflectedEquation
  obtain ⟨constant, hconstant, hestimate⟩ := interior_H2_estimate_W12_of_isLipCoeff (n := 2)
    operator isOpen_ball hoperator (isCompact_closedBall patch.base (radius / 4))
    (closedBall_subset_ball hquarter)
  refine ⟨operator, ⟨hoperator⟩, htransport, hzeroth,
    (fun point hpoint => funext fun row => funext fun column => hprincipal point hpoint row column),
    reflectedGraph, reflectedSource, hsolution, ?_, ?_, hsourceReflected.coeFn_toLp,
    constant, hconstant, ?_⟩
  · change (hvalueReflected.toLp (evenExtension 0 scalar) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict inner] evenExtension 0 scalar
    exact hvalueReflected.coeFn_toLp
  · intro direction
    change ((hgradientReflected direction).toLp (gradientExtension 0 gradient direction) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict inner] gradientExtension 0 gradient direction
    exact (hgradientReflected direction).coeFn_toLp
  · intro first second
    exact hestimate reflectedGraph reflectedSource hsolution first second

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicBoundaryPDE
