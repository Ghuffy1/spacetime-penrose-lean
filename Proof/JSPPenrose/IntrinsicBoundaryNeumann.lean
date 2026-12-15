module

public import JSPPenrose.IntrinsicBoundarySmoothness
public import JSPPenrose.WeakBoundaryNeumann
public import JSPPenrose.BoundaryRawWeakRestoration

/-!
The actual variational equation determines homogeneous Neumann data for
its unknown. A smooth local representative inherits that equation by
its almost-everywhere gradient identities. Its coordinate source is
continuous, and the local weak equation recovers the classical normal
derivative. Adding the prescribed lift adds its normal derivative.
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

local instance intrinsicBoundaryNeumannMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicBoundaryNeumannBorelSpace : BorelSpace M := ⟨rfl⟩

def smoothCoordinateSource (data : SmoothInitialData M) (patch : BoundaryScalarPatch data)
    (representative : SpatialPoint → ℝ) (drift regularizer forcing lift : M → ℝ) :
    SpatialPoint → ℝ :=
  fun point => Real.sqrt (patch.regularityMetric point).det *
    (drift (patch.coordinates.parametrization point) * RegularizedNorm.metricValue
      (coordinatePrincipal patch.regularityMetric point)
      (gradientWithin representative (closedUpperHalfSpace (0 : SpatialIndex)) point +
        gradientWithin (lift ∘ patch.coordinates.parametrization)
          (closedUpperHalfSpace (0 : SpatialIndex)) point)
      (regularizer (patch.coordinates.parametrization point)) +
        forcing (patch.coordinates.parametrization point))

theorem coordinateSource_eq_smooth_ae
    (data : SmoothInitialData M) (patch : BoundaryScalarPatch data)
    {outerRadius radius : ℝ} (hradii : radius ≤ outerRadius)
    (graph : H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base outerRadius))
    (representative : SpatialPoint → ℝ)
    (hpartial : ∀ direction : SpatialIndex, withinPartial 0 direction representative
      =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
        (graph direction.succ : SpatialPoint → ℝ))
    (drift regularizer forcing lift : M → ℝ) :
    coordinateSource data patch graph drift regularizer forcing lift
      =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
        smoothCoordinateSource data patch representative drift regularizer forcing lift := by
  have hsubset : openUpperHalfBall (0 : SpatialIndex) patch.base radius ⊆
      openUpperHalfBall (0 : SpatialIndex) patch.base outerRadius :=
    inter_subset_inter_left _ (ball_subset_ball hradii)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset
    (coordinateGradientMap_ae _ graph), Filter.eventually_all.mpr hpartial]
      with point hgradient hpartials
  have hvector : coordinateGradientMap
      (openUpperHalfBall (0 : SpatialIndex) patch.base outerRadius) graph point =
      gradientWithin representative (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    rw [hgradient]
    ext direction
    simpa only [PiLp.toLp_apply, gradientWithin_coordinate_apply] using (hpartials direction).symm
  simp only [coordinateSource, smoothCoordinateSource, hvector]

theorem smoothCoordinateSource_continuousOn
    (data : SmoothInitialData M) (patch : BoundaryScalarPatch data)
    {radius : ℝ} (hradiusPatch : radius < patch.radius)
    (representative : SpatialPoint → ℝ)
    (hsmooth : ∀ point ∈ ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ representative (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    ContinuousOn (smoothCoordinateSource data patch representative drift regularizer forcing lift)
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius) := by
  obtain ⟨hmetric, hpositive⟩ := patch.regularityMetric_smooth_and_positive hradiusPatch.le
  intro point hpoint
  have hclosed : point ∈ closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex) :=
    ⟨ball_subset_closedBall hpoint.1, (show 0 < point (0 : SpatialIndex) from hpoint.2).le⟩
  have hhalf : point ∈ ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex) :=
    ⟨hpoint.1, hclosed.2⟩
  have hpatch : point ∈ ball patch.base patch.radius ∩ closedUpperHalfSpace (0 : SpatialIndex) :=
    ⟨ball_subset_ball hradiusPatch.le hpoint.1, hclosed.2⟩
  have hscalar (value : M → ℝ) (hvalue : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ value) :=
    patch.scalar_contDiffWithinAt_of_contMDiff le_rfl value hvalue hpatch
  have hcoefficient : ContinuousWithinAt
      (fun other => coordinatePrincipal patch.regularityMetric other)
      (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    change ContinuousWithinAt
      (fun other => RegularizedNorm.matrixOperatorMap ((patch.regularityMetric other)⁻¹))
      (closedUpperHalfSpace (0 : SpatialIndex)) point
    exact RegularizedNorm.matrixOperatorMap.continuous.continuousAt.comp_continuousWithinAt
      (contDiffWithinAt_tensor_inverse (hmetric point hclosed)
        (hpositive point hclosed).det_pos.ne').continuousWithinAt
  have hgradient : ContinuousWithinAt
      (gradientWithin representative (closedUpperHalfSpace (0 : SpatialIndex)))
      (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    change ContinuousWithinAt
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
        (fderivWithin ℝ representative (closedUpperHalfSpace (0 : SpatialIndex)) other))
      (closedUpperHalfSpace (0 : SpatialIndex)) point
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp_continuousWithinAt
      ((hsmooth point hhalf).continuousWithinAt_fderivWithin
        (uniqueDiffOn_closedUpperHalfSpace 0) (by simp) hclosed.2)
  have hliftGradient : ContinuousWithinAt
      (gradientWithin (lift ∘ patch.coordinates.parametrization) (closedUpperHalfSpace (0 : SpatialIndex)))
      (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    change ContinuousWithinAt
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
        (fderivWithin ℝ (lift ∘ patch.coordinates.parametrization)
          (closedUpperHalfSpace (0 : SpatialIndex)) other))
      (closedUpperHalfSpace (0 : SpatialIndex)) point
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp_continuousWithinAt
      ((hscalar lift hlift).continuousWithinAt_fderivWithin
        (uniqueDiffOn_closedUpperHalfSpace 0) (by simp) hclosed.2)
  have hvector := hgradient.add hliftGradient
  have hnorm : ContinuousWithinAt
      (fun other => RegularizedNorm.metricValue (coordinatePrincipal patch.regularityMetric other)
        (gradientWithin representative (closedUpperHalfSpace (0 : SpatialIndex)) other +
          gradientWithin (lift ∘ patch.coordinates.parametrization)
            (closedUpperHalfSpace (0 : SpatialIndex)) other)
        (regularizer (patch.coordinates.parametrization other)))
      (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    ((hcoefficient.clm_apply hvector).inner hvector).add
      ((hscalar regularizer hregularizer).continuousWithinAt.pow 2) |>.sqrt
  have hdensity : ContinuousWithinAt (fun other => Real.sqrt (patch.regularityMetric other).det)
      (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (contDiffWithinAt_tensor_det fun row column =>
      (tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt point
        (hmetric point hclosed)).continuousWithinAt.sqrt
  have hsource := hdensity.mul
    (((hscalar drift hdrift).continuousWithinAt.mul hnorm).add
      (hscalar forcing hforcing).continuousWithinAt)
  change ContinuousWithinAt
    (smoothCoordinateSource data patch representative drift regularizer forcing lift)
    (openUpperHalfBall (0 : SpatialIndex) patch.base radius) point
  apply hsource.mono
  intro other hother
  change 0 ≤ other (0 : SpatialIndex)
  exact (show 0 < other (0 : SpatialIndex) from hother.2).le

theorem normal_derivative_eq_zero_of_smooth_representative
    (data : SmoothInitialData M) (patch : BoundaryScalarPatch data)
    {outerRadius radius : ℝ} (hradii : radius ≤ outerRadius)
    (houterPatch : outerRadius < patch.radius)
    (graph : H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base outerRadius))
    (representative : SpatialPoint → ℝ)
    (hpartial : ∀ direction : SpatialIndex, withinPartial 0 direction representative
      =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
        (graph direction.succ : SpatialPoint → ℝ))
    (hsmooth : ∀ point ∈ ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ representative (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hsourceLp : MemLp (coordinateSource data patch graph drift regularizer forcing lift) 2
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base outerRadius)))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTest (ball patch.base outerRadius) test →
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base outerRadius,
          weightedInverseMetric patch.regularityMetric point row column *
            graph row.succ point * partialD column test point) =
        ∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base outerRadius,
          coordinateSource data patch graph drift regularizer forcing lift point * test point) :
    ∀ point ∈ ball patch.base radius, point (0 : SpatialIndex) = 0 →
      partialDerivativeWithin (closedUpperHalfSpace (0 : SpatialIndex)) 0 representative point = 0 := by
  classical
  let outer := openUpperHalfBall (0 : SpatialIndex) patch.base outerRadius
  let inner := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  let compact := closedBall patch.base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let matrix := weightedInverseMetric patch.regularityMetric
  let source := coordinateSource data patch graph drift regularizer forcing lift
  let smoothSource := smoothCoordinateSource data patch representative drift regularizer forcing lift
  have hinnerOuter : inner ⊆ outer := inter_subset_inter_left _ (ball_subset_ball hradii)
  have houterOpen : IsOpen outer := isOpen_openUpperHalfBall 0 patch.base outerRadius
  have hinnerOpen : IsOpen inner := isOpen_openUpperHalfBall 0 patch.base radius
  have hcompact : IsCompact compact := (isCompact_closedBall patch.base outerRadius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  have houterCompact : outer ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point (0 : SpatialIndex)
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  obtain ⟨hmetric, hpositive⟩ := patch.regularityMetric_smooth_and_positive houterPatch.le
  have hmatrix : ContinuousOn matrix compact := fun point hpoint =>
    ((weightedInverseMetric_contDiffWithinAt (hmetric point hpoint)
      (hpositive point hpoint).det_pos).continuousWithinAt).mono inter_subset_right
  have hentry (row column : SpatialIndex) : MemLp (fun point => matrix point row column) ⊤
      (volume.restrict outer) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact houterOpen.measurableSet hcompact houterCompact
      ((tensorEntryMap row column).continuous.comp_continuousOn hmatrix) ⊤
  have hsourceEq : source =ᵐ[volume.restrict inner] smoothSource :=
    coordinateSource_eq_smooth_ae data patch hradii graph representative hpartial drift regularizer forcing lift
  have hresidual : ∀ test : SpatialPoint → ℝ, IsTest (ball patch.base radius) test →
      (∫ point in inner,
        (∑ index, partialDerivative index test point *
          laplacianFluxVectorWithin patch.regularityMetric (closedUpperHalfSpace (0 : SpatialIndex))
            representative point index) - test point * smoothSource point) = 0 := by
    intro test htest
    have htestOuter : IsTest (ball patch.base outerRadius) test :=
      ⟨htest.1, htest.2.1, htest.2.2.trans (ball_subset_ball hradii)⟩
    have hterm (row column : SpatialIndex) : IntegrableOn
        (fun point => matrix point row column * graph row.succ point * partialD column test point)
        outer volume := by
      have hcoefficientGradient : MemLp
          (fun point => matrix point row column * graph row.succ point) 2 (volume.restrict outer) :=
        (hentry row column).mul (Lp.memLp (graph row.succ))
      have htestPartial : MemLp (partialD column test) 2 (volume.restrict outer) :=
        (((htest.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (htest.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single column 1))).restrict outer
      exact hcoefficientGradient.integrable_mul htestPartial
    have hsum : IntegrableOn (fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        matrix point row column * graph row.succ point * partialD column test point) outer volume :=
      integrable_finsetSum _ fun row _ => integrable_finsetSum _ fun column _ => hterm row column
    have htestMem : MemLp test (2 : ℝ≥0∞) (volume.restrict outer) :=
      (htest.1.continuous.memLp_of_hasCompactSupport htest.2.1).restrict outer
    have hsourceTest : IntegrableOn (fun point => source point * test point) outer volume :=
      hsourceLp.integrable_mul htestMem
    have hsumIntegral : (∫ point in outer, ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        matrix point row column * graph row.succ point * partialD column test point) =
        ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          ∫ point in outer, matrix point row column * graph row.succ point * partialD column test point := by
      rw [integral_finsetSum _ (fun row _ => integrable_finsetSum _ (fun column _ => hterm row column))]
      apply Finset.sum_congr rfl
      intro row _
      exact integral_finsetSum _ (fun column _ => hterm row column)
    have hzeroOuter : (∫ point in outer,
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          matrix point row column * graph row.succ point * partialD column test point) -
            source point * test point) = 0 := by
      rw [integral_sub hsum hsourceTest, hsumIntegral]
      exact sub_eq_zero.mpr (hweak test htestOuter)
    have hrestrict : (∫ point in outer,
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          matrix point row column * graph row.succ point * partialD column test point) -
            source point * test point) =
        ∫ point in inner,
          (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            matrix point row column * graph row.succ point * partialD column test point) -
              source point * test point := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero houterOpen.measurableSet hinnerOuter
      intro point hpoint
      have houtside : point ∉ tsupport test := fun h => hpoint.2 ⟨htest.2.2 h, hpoint.1.2⟩
      have hpartialZero (direction : SpatialIndex) : partialD direction test point = 0 := by
        unfold partialD
        rw [fderiv_of_notMem_tsupport ℝ houtside]
        simp
      simp only [hpartialZero, mul_zero, Finset.sum_const_zero,
        image_eq_zero_of_notMem_tsupport houtside, sub_self]
    rw [hrestrict] at hzeroOuter
    have hpointwise : (fun point =>
        (∑ index, partialDerivative index test point *
          laplacianFluxVectorWithin patch.regularityMetric (closedUpperHalfSpace (0 : SpatialIndex))
            representative point index) - test point * smoothSource point)
        =ᵐ[volume.restrict inner] fun point =>
          (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            matrix point row column * graph row.succ point * partialD column test point) -
              source point * test point := by
      filter_upwards [hsourceEq, Filter.eventually_all.mpr hpartial,
        ae_restrict_mem hinnerOpen.measurableSet] with point hsourcePoint hpartials hpoint
      have hsymmetry (row column : SpatialIndex) : matrix point column row = matrix point row column := by
        change Real.sqrt (patch.regularityMetric point).det * (patch.regularityMetric point)⁻¹ column row =
          Real.sqrt (patch.regularityMetric point).det * (patch.regularityMetric point)⁻¹ row column
        congr 1
        simpa only [star_trivial] using
          (Matrix.posDef_inv_iff.mpr (hpositive point (houterCompact (hinnerOuter hpoint)))).isHermitian.apply row column
      have hpair : (∑ index, partialDerivative index test point *
          laplacianFluxVectorWithin patch.regularityMetric (closedUpperHalfSpace (0 : SpatialIndex))
            representative point index) =
          ∑ row : SpatialIndex, ∑ column : SpatialIndex,
            matrix point row column * graph row.succ point * partialD column test point := by
        simp only [laplacianFluxVectorWithin, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro row _
        apply Finset.sum_congr rfl
        intro column _
        change partialDerivative column test point * (matrix point column row *
          withinPartial 0 row representative point) = _
        rw [hpartials row, hsymmetry]
        change partialDerivative column test point * (matrix point row column * graph row.succ point) =
          matrix point row column * graph row.succ point * partialDerivative column test point
        ring
      rw [hpair, hsourcePoint]
      ring
    exact (integral_congr_ae hpointwise).trans hzeroOuter
  have hradiusPatch : radius < patch.radius := hradii.trans_lt houterPatch
  apply HalfSpaceClassicalWeakForm.normal_derivative_eq_zero_of_local_metric_weak_equation
    0 isOpen_ball patch.regularityMetric representative smoothSource
  · intro point hpoint hnonnegative
    exact hmetric point ⟨ball_subset_closedBall (ball_subset_ball hradii hpoint), hnonnegative⟩
  · intro point hpoint hnonnegative
    exact (hsmooth point ⟨hpoint, hnonnegative⟩).of_le (by norm_num)
  · intro point hpoint hnonnegative
    exact hpositive point ⟨ball_subset_closedBall (ball_subset_ball hradii hpoint), hnonnegative⟩
  · intro point hpoint hzero index hindex
    have hmixed := patch.regularityPrincipal_mixed_zero houterPatch index 0
      (fun h => hindex (h.mpr rfl)) point (ball_subset_ball hradii hpoint) hzero
    change Real.sqrt (patch.regularityMetric point).det * (patch.regularityMetric point)⁻¹ 0 index = 0 at hmixed
    exact (mul_eq_zero.mp hmixed).resolve_left
      (Real.sqrt_pos.mpr (hpositive point
        ⟨ball_subset_closedBall (ball_subset_ball hradii hpoint), hzero.ge⟩).det_pos).ne'
  · exact smoothCoordinateSource_continuousOn data patch hradiusPatch representative hsmooth
      drift regularizer forcing lift hdrift hregularizer hforcing hlift
  · exact hresidual

theorem exists_smooth_neumann_representative_at_boundary_point
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain) (point : BoundaryPoint M) (hpoint : point.val ∈ domain)
    (endChart : AsymptoticEnd M) (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift.continuous hregularizer.continuous hforcing.continuous hlift function)
          (IntrinsicH1.valueMap data hcompact test)) :
    ∃ patch : BoundaryScalarPatch data, patch.center = point ∧
      ∃ radius : ℝ, 0 < radius ∧ radius < patch.radius ∧
        (∀ coordinate ∈ ball patch.base radius ∩ range (𝓡∂ 3),
          patch.coordinates.parametrization coordinate ∈ domain) ∧
        ∃ representative : SpatialPoint → ℝ,
          (representative =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
            (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ patch.coordinates.parametrization) ∧
          (∀ coordinate ∈ ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
            ContDiffWithinAt ℝ ∞ representative (closedUpperHalfSpace (0 : SpatialIndex)) coordinate) ∧
          ∀ coordinate ∈ ball patch.base radius, coordinate (0 : SpatialIndex) = 0 →
            partialDerivativeWithin (closedUpperHalfSpace (0 : SpatialIndex)) 0 representative coordinate = 0 := by
  obtain ⟨initialPatch, hinitialCenter⟩ := BoundaryScalarPatch.exists_centered data point
  have hinitialDomain : initialPatch.center.val ∈ domain := by
    simpa only [hinitialCenter] using hpoint
  obtain ⟨patch, hcenter, _hchange, _hcoordinate, _hparametrization,
    outerRadius, houterPositive, houterPatch, hinside, inverse, hinverse, hinverseEq,
    measureBound, hmeasureBound, hdomination, localGraph, hgraph, _hvalue,
    hrepresentative, _hweak, _constant, _hconstant, _hestimate, _hgenerator⟩ :=
    IntrinsicH1.exists_boundary_local_coordinate_map_inside_open
      data hcompact hopen initialPatch hinitialDomain
  obtain ⟨operator, ⟨hoperator⟩, htransport, hzeroth, hprincipal,
    reflectedGraph, reflectedSource, hsolution, hreflectedValue, hreflectedGradient,
    hreflectedSource, _hsecond⟩ :=
    exists_reflected_H2_of_variational_equation data hcompact patch endChart
      outerRadius houterPositive houterPatch hinside inverse hinverse hinverseEq
      measureBound hmeasureBound hdomination localGraph hgraph hrepresentative
      drift regularizer forcing lift hdrift.continuous hregularizer.continuous
      hforcing.continuous hlift function hequation
  have hhalfPositive : 0 < outerRadius / 2 := half_pos houterPositive
  have hhalfRadius : outerRadius / 2 < outerRadius := half_lt_self houterPositive
  obtain ⟨representative, hvalue, hpartials, hsmooth⟩ :=
    exists_smooth_representative_of_reflected_coordinate_solution data patch
      hhalfPositive (hhalfRadius.trans houterPatch) hhalfRadius.le (localGraph function)
      operator hoperator htransport hzeroth hprincipal reflectedGraph reflectedSource
      hsolution hreflectedValue hreflectedGradient drift regularizer forcing lift
      hdrift hregularizer hforcing hlift hregularizerPositive hreflectedSource
  let radius := (outerRadius / 2) / 8
  have hradiusPositive : 0 < radius := div_pos hhalfPositive (by norm_num)
  have hradiusOuter : radius < outerRadius := by dsimp only [radius]; linarith
  obtain ⟨hsourceLp, hneumannWeak⟩ := neumann_weak_identity_of_variational_equation
    data hcompact patch endChart outerRadius houterPositive houterPatch hinside
      inverse hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hrepresentative
      drift regularizer forcing lift hdrift.continuous hregularizer.continuous hforcing.continuous
      hlift function hequation
  have hnormal := normal_derivative_eq_zero_of_smooth_representative data patch hradiusOuter.le houterPatch
    (localGraph function) representative hpartials hsmooth drift regularizer forcing lift
    hdrift hregularizer hforcing hlift hsourceLp hneumannWeak
  refine ⟨patch, hcenter.trans hinitialCenter, radius, hradiusPositive,
    hradiusOuter.trans houterPatch, ?_, representative, ?_, hsmooth, hnormal⟩
  · intro coordinate hcoordinate
    exact hinside coordinate ⟨ball_subset_ball hradiusOuter.le hcoordinate.1, hcoordinate.2⟩
  · exact hvalue.trans (ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ (ball_subset_ball hradiusOuter.le)) (hrepresentative function))

theorem local_manifold_representative_neumann
    (data : SmoothInitialData M) (patch : BoundaryScalarPatch data)
    {radius : ℝ} (hradius : 0 < radius) (hradiusPatch : radius < patch.radius)
    (representative : SpatialPoint → ℝ)
    (hsmooth : ∀ coordinate ∈ ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ representative (closedUpperHalfSpace (0 : SpatialIndex)) coordinate)
    (hnormal : ∀ coordinate ∈ ball patch.base radius, coordinate (0 : SpatialIndex) = 0 →
      partialDerivativeWithin (closedUpperHalfSpace (0 : SpatialIndex)) 0 representative coordinate = 0) :
    let localRepresentative : M → ℝ := representative ∘ patch.coordinates.coordinate
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ localRepresentative patch.center.val ∧
      mvfderiv (I := 𝓡∂ 3) localRepresentative patch.center.val
        (data.boundaryUnitNormal.value patch.center) = 0 := by
  let localRepresentative : M → ℝ := representative ∘ patch.coordinates.coordinate
  have hcoordinateCenter : patch.coordinates.coordinate patch.center.val = patch.base := by
    change patch.change.symm patch.base = patch.base
    exact patch.inverse_base
  let neighborhood : Set M := patch.coordinates.domain ∩
    patch.coordinates.coordinate ⁻¹' ball patch.base radius
  have hopen : IsOpen neighborhood :=
    patch.coordinates.coordinate_smooth.continuousOn.isOpen_inter_preimage
      patch.coordinates.domain_open isOpen_ball
  have hcenter : patch.center.val ∈ neighborhood := by
    refine ⟨patch.coordinates.center_mem_domain, ?_⟩
    change patch.coordinates.coordinate patch.center.val ∈ ball patch.base radius
    rw [hcoordinateCenter]
    exact mem_ball_self hradius
  have hmaps : MapsTo patch.coordinates.coordinate neighborhood
      (ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) := by
    intro point hpoint
    refine ⟨hpoint.2, ?_⟩
    have h := patch.coordinates.target_subset_model (patch.coordinates.coordinate_mapsTo hpoint.1)
    simpa only [BoundaryScalarPatch.coordinates, range_modelWithCornersEuclideanHalfSpace,
      closedUpperHalfSpace] using h
  have hrepresentativeOn : ContDiffOn ℝ ∞ representative
      (ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
    fun point hpoint => (hsmooth point hpoint).mono inter_subset_right
  have hlocal : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ localRepresentative neighborhood :=
    hrepresentativeOn.contMDiffOn.comp (patch.coordinates.coordinate_smooth.mono inter_subset_left) hmaps
  have hlocalAt : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ localRepresentative patch.center.val :=
    hlocal.contMDiffAt (hopen.mem_nhds hcenter)
  have hbase : patch.base ∈ ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex) :=
    ⟨mem_ball_self hradius, patch.base_normal.ge⟩
  have hequal : (localRepresentative ∘ patch.coordinates.parametrization)
      =ᶠ[𝓝[closedUpperHalfSpace (0 : SpatialIndex)] patch.base] representative := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hbase.1), self_mem_nhdsWithin]
      with coordinate hball hhalf
    have htarget : coordinate ∈ patch.coordinates.target := by
      refine ⟨ball_subset_closedBall (ball_subset_ball hradiusPatch.le hball), ?_⟩
      simpa only [range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace] using hhalf
    change representative (patch.coordinates.coordinate (patch.coordinates.parametrization coordinate)) =
      representative coordinate
    rw [patch.coordinates.coordinate_parametrization coordinate htarget]
  have hequalBase : localRepresentative (patch.coordinates.parametrization patch.base) =
      representative patch.base := by
    have htargetBase : patch.base ∈ patch.coordinates.target :=
      ⟨mem_closedBall_self patch.radius_pos.le, by
        rw [range_modelWithCornersEuclideanHalfSpace]; exact patch.base_normal.ge⟩
    change representative (patch.coordinates.coordinate (patch.coordinates.parametrization patch.base)) =
      representative patch.base
    rw [patch.coordinates.coordinate_parametrization patch.base htargetBase]
  have hderivative : fderivWithin ℝ (localRepresentative ∘ patch.coordinates.parametrization)
      (closedUpperHalfSpace (0 : SpatialIndex)) patch.base =
      fderivWithin ℝ representative (closedUpperHalfSpace (0 : SpatialIndex)) patch.base :=
    hequal.fderivWithin_eq hequalBase
  have hzero : laplacianFluxVectorWithin patch.regularityMetric
      (range (𝓡∂ 3)) (localRepresentative ∘ patch.coordinates.parametrization) patch.base 0 = 0 := by
    unfold laplacianFluxVectorWithin
    rw [Finset.sum_eq_single 0]
    · change weightedInverseMetric patch.regularityMetric patch.base 0 0 *
        fderivWithin ℝ (localRepresentative ∘ patch.coordinates.parametrization)
          (range (𝓡∂ 3)) patch.base (spatialDirection 0) = 0
      rw [show range (𝓡∂ 3) = closedUpperHalfSpace (0 : SpatialIndex) by
        ext point; simp only [range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace, mem_setOf_eq]]
      rw [hderivative]
      change weightedInverseMetric patch.regularityMetric patch.base 0 0 *
        partialDerivativeWithin (closedUpperHalfSpace (0 : SpatialIndex)) 0 representative patch.base = 0
      rw [hnormal patch.base hbase.1 patch.base_normal, mul_zero]
    · intro index _ hindex
      have hmixed := patch.regularityPrincipal_mixed_zero hradiusPatch
        index 0 (fun h => hindex (h.mpr rfl)) patch.base
        (mem_ball_self hradius) patch.base_normal
      change weightedInverseMetric patch.regularityMetric patch.base 0 index * _ = 0
      have hentry : weightedInverseMetric patch.regularityMetric patch.base 0 index = 0 := by
        change Real.sqrt (patch.regularityMetric patch.base).det *
          (patch.regularityMetric patch.base)⁻¹ 0 index = 0 at hmixed ⊢
        exact hmixed
      rw [hentry, zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_univ 0)).elim
  have hsource : patch.center.val ∈ (chartAt (EuclideanHalfSpace 3) patch.center.val).source :=
    _root_.mem_chart_source (EuclideanHalfSpace 3) patch.center.val
  have hflux := BoundaryPoint.sheared_laplacianFlux_normal patch.center data localRepresentative patch.center
    hsource (hlocalAt.mdifferentiableAt (by simp))
  change laplacianFluxVectorWithin patch.regularityMetric (range (𝓡∂ 3))
    (localRepresentative ∘ patch.coordinates.parametrization) patch.base 0 =
    BoundaryPoint.coordinateBoundaryDensity patch.center data patch.base *
      mvfderiv (I := 𝓡∂ 3) localRepresentative patch.center.val
        (data.boundaryUnitNormal.value patch.center) at hflux
  have hdensity : 0 < BoundaryPoint.coordinateBoundaryDensity patch.center data patch.base := by
    have hequal := BoundaryPoint.scalarFluxNormalFactor_eq patch.center data patch.center hsource
    change BoundaryPoint.scalarFluxNormalFactor patch.center data patch.center =
      BoundaryPoint.coordinateBoundaryDensity patch.center data patch.base at hequal
    rw [← hequal]
    exact BoundaryPoint.scalarFluxNormalFactor_pos patch.center data patch.center hsource
  rw [hzero] at hflux
  exact ⟨hlocalAt, (mul_eq_zero.mp hflux.symm).resolve_left hdensity.ne'⟩

theorem exists_smooth_intrinsic_neumann_at_boundary_point
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain) (point : BoundaryPoint M) (hpoint : point.val ∈ domain)
    (endChart : AsymptoticEnd M) (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift.continuous hregularizer.continuous hforcing.continuous hlift function)
          (IntrinsicH1.valueMap data hcompact test)) :
    ∃ patch : BoundaryScalarPatch data, patch.center = point ∧
      ∃ radius : ℝ, 0 < radius ∧ radius < patch.radius ∧
        (∀ coordinate ∈ ball patch.base radius ∩ range (𝓡∂ 3),
          patch.coordinates.parametrization coordinate ∈ domain) ∧
        ∃ representative : SpatialPoint → ℝ,
          (representative =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
            (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ patch.coordinates.parametrization) ∧
          (∀ coordinate ∈ ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
            ContDiffWithinAt ℝ ∞ representative (closedUpperHalfSpace (0 : SpatialIndex)) coordinate) ∧
          (∀ coordinate ∈ ball patch.base radius, coordinate (0 : SpatialIndex) = 0 →
            partialDerivativeWithin (closedUpperHalfSpace (0 : SpatialIndex)) 0 representative coordinate = 0) ∧
          let localRepresentative : M → ℝ := representative ∘ patch.coordinates.coordinate
          ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ localRepresentative point.val ∧
            mvfderiv (I := 𝓡∂ 3) localRepresentative point.val
              (data.boundaryUnitNormal.value point) = 0 ∧
            mvfderiv (I := 𝓡∂ 3) (fun other => localRepresentative other + lift other) point.val
              (data.boundaryUnitNormal.value point) =
                mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) := by
  obtain ⟨patch, hcenter, radius, hradius, hradiusPatch, hinside, representative,
    hvalue, hsmooth, hnormal⟩ := exists_smooth_neumann_representative_at_boundary_point
      data hcompact hopen point hpoint endChart drift regularizer forcing lift
      hdrift hregularizer hforcing hlift hregularizerPositive function hequation
  obtain ⟨hlocal, hlocalNormal⟩ := local_manifold_representative_neumann
    data patch hradius hradiusPatch representative hsmooth hnormal
  have hcenterValue : patch.center.val = point.val :=
    congrArg (fun center : BoundaryPoint M => center.val) hcenter
  have hlocalAt : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (representative ∘ patch.coordinates.coordinate) point.val := by
    simpa only [hcenterValue] using hlocal
  have hnormalAt : mvfderiv (I := 𝓡∂ 3) (representative ∘ patch.coordinates.coordinate) point.val
      (data.boundaryUnitNormal.value point) = 0 := by
    have hequal := congrArg
      (fun center : BoundaryPoint M =>
        mvfderiv (I := 𝓡∂ 3) (representative ∘ patch.coordinates.coordinate) center.val
          (data.boundaryUnitNormal.value center)) hcenter
    exact hequal.symm.trans hlocalNormal
  refine ⟨patch, hcenter, radius, hradius, hradiusPatch, hinside, representative,
    hvalue, hsmooth, hnormal, hlocalAt, hnormalAt, ?_⟩
  change mvfderiv (I := 𝓡∂ 3) ((representative ∘ patch.coordinates.coordinate) + lift) point.val
    (data.boundaryUnitNormal.value point) = _
  rw [mvfderiv_add (hlocalAt.mdifferentiableAt (by simp))
    (hlift.mdifferentiableAt (by simp)), ContinuousLinearMap.add_apply, hnormalAt, zero_add]

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicBoundaryPDE
