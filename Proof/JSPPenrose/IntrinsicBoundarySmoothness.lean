module

public import JSPPenrose.IntrinsicBoundaryLocalRegularity
public import JSPPenrose.IntrinsicBoundaryReflectedSource
public import JSPPenrose.SemilinearBoundarySmoothness
public import JSPPenrose.BoundaryScalarBootstrapData

/-!
Smooth intrinsic coefficients with positive regularization give a smooth
one-sided representative of an intrinsic variational solution near every
physical boundary point of its open domain. The source formula, reflected
weak solution and coefficient derivatives used by the bootstrap are
derived from the actual intrinsic equation and the sheared metric.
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

local instance intrinsicBoundarySmoothnessMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicBoundarySmoothnessBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_smooth_representative_of_reflected_coordinate_solution
    (data : SmoothInitialData M) (patch : BoundaryScalarPatch data)
    {radius reflectedRadius : ℝ} (hreflectedPositive : 0 < reflectedRadius)
    (hreflectedPatch : reflectedRadius < patch.radius) (hradii : reflectedRadius ≤ radius)
    (graph : H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = (fun _ _ => 0)) (hzeroth : operator.c = (fun _ => 0))
    (hprincipal : ∀ point ∈ ball patch.base reflectedRadius,
      operator.a point = reflectedMatrix 0 (weightedInverseMetric patch.regularityMetric) point)
    (reflectedGraph : H1amb (ball patch.base reflectedRadius))
    (reflectedSource : L2D (ball patch.base reflectedRadius))
    (hsolution : IsLocalWeakSolution operator (ball patch.base reflectedRadius)
      reflectedGraph reflectedSource)
    (hvalue : (reflectedGraph 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball patch.base reflectedRadius)] evenExtension 0 (graph 0))
    (hgradient : ∀ direction : SpatialIndex,
      (reflectedGraph direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball patch.base reflectedRadius)]
          gradientExtension 0 (fun index => graph index.succ) direction)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hsource : (reflectedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball patch.base reflectedRadius)]
        evenExtension 0 (coordinateSource data patch graph drift regularizer forcing lift)) :
    ∃ representative : SpatialPoint → ℝ,
      (representative =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base (reflectedRadius / 8))]
        (graph 0 : SpatialPoint → ℝ)) ∧
      (∀ direction : SpatialIndex, withinPartial 0 direction representative
        =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base (reflectedRadius / 8))]
          (graph direction.succ : SpatialPoint → ℝ)) ∧
      ∀ point ∈ ball patch.base (reflectedRadius / 8) ∩ closedUpperHalfSpace (0 : SpatialIndex),
        ContDiffWithinAt ℝ ∞ representative (closedUpperHalfSpace (0 : SpatialIndex)) point := by
  let unit := reflectedRadius / 8
  let compact := closedBall patch.base reflectedRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let coefficient : TensorField := fun point => (patch.regularityMetric point)⁻¹
  let principal := weightedInverseMetric patch.regularityMetric
  let weight : SpatialPoint → ℝ := fun point =>
    Real.sqrt (patch.regularityMetric point).det * drift (patch.coordinates.parametrization point)
  let coordinateRegularizer : SpatialPoint → ℝ := regularizer ∘ patch.coordinates.parametrization
  let coordinateForcing : SpatialPoint → ℝ := fun point =>
    Real.sqrt (patch.regularityMetric point).det * forcing (patch.coordinates.parametrization point)
  let shift : SpatialPoint → SpatialPoint :=
    gradientWithin (lift ∘ patch.coordinates.parametrization) (closedUpperHalfSpace (0 : SpatialIndex))
  have hunit : 0 < unit := div_pos hreflectedPositive (by norm_num)
  have hunitRep : unit < 2 * unit := by linarith
  have hrepH3 : 2 * unit < 3 * unit := by linarith
  have hh3Middle : 3 * unit < 4 * unit := by linarith
  have hmiddleSource : 4 * unit < 5 * unit := by linarith
  have hsourceH2 : 5 * unit < 6 * unit := by linarith
  have hh2Outer : 6 * unit < reflectedRadius := by dsimp only [unit] at *; linarith
  have hmiddleOuter : 4 * unit < reflectedRadius := hmiddleSource.trans (hsourceH2.trans hh2Outer)
  have hh2Subset : closedBall patch.base (6 * unit) ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆
      compact := fun _ hpoint => ⟨closedBall_subset_closedBall hh2Outer.le hpoint.1, hpoint.2⟩
  have hmiddleSubset : closedBall patch.base (4 * unit) ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆
      compact := fun _ hpoint => ⟨closedBall_subset_closedBall hmiddleOuter.le hpoint.1, hpoint.2⟩
  obtain ⟨hmetric, hpositive⟩ := patch.regularityMetric_smooth_and_positive hreflectedPatch.le
  have hprincipalSmooth (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ principal (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    weightedInverseMetric_contDiffWithinAt (hmetric point hpoint) (hpositive point hpoint).det_pos
  have hmixed : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ ball patch.base reflectedRadius, point 0 = 0 → principal point row column = 0 := by
    intro row column hparity point hpoint hzero
    have hcompact : point ∈ compact := ⟨ball_subset_closedBall hpoint, hzero.ge⟩
    rw [show principal point = transposedWeightedInverseMetric patch.regularityMetric point from
      (transposedWeightedInverseMetric_eq (hpositive point hcompact)).symm]
    exact patch.regularityPrincipal_mixed_zero hreflectedPatch row column hparity point hpoint hzero
  have hprincipalPositive (point : SpatialPoint) (hpoint : point ∈ compact) :
      0 < principal point 0 0 := by
    change 0 < Real.sqrt (patch.regularityMetric point).det * (patch.regularityMetric point)⁻¹ 0 0
    exact mul_pos (Real.sqrt_pos.2 (hpositive point hpoint).det_pos)
      (Matrix.posDef_inv_iff.mpr (hpositive point hpoint)).diag_pos
  obtain ⟨thirdCoefficients⟩ := BoundaryH3.exists_boundaryThirdDerivativeCoefficients
    operator hoperator principal patch.base patch.base_normal
    (3 * unit) (4 * unit) reflectedRadius (by positivity) hh3Middle hmiddleOuter
    (fun row column point hpoint =>
      ((tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt point
        (hprincipalSmooth point (hmiddleSubset hpoint))).of_le (by simp)) hmixed hprincipal
  have hscalar (value : M → ℝ) (hvalue : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ value)
      (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (value ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    patch.scalar_contDiffWithinAt_of_contMDiff le_rfl value hvalue
      ⟨closedBall_subset_ball hreflectedPatch hpoint.1, hpoint.2⟩
  have hdensity (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (fun other => Real.sqrt (patch.regularityMetric other).det)
        (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    have hdet := contDiffWithinAt_tensor_det (fun first second =>
      (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point (hmetric point hpoint))
    exact hdet.sqrt (hpositive point hpoint).det_pos.ne'
  have hcoefficient (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ coefficient (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    contDiffWithinAt_tensor_inverse (hmetric point hpoint) (hpositive point hpoint).det_pos.ne'
  have hweight (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ weight (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (hdensity point hpoint).mul (hscalar drift hdrift point hpoint)
  have hcoordinateRegularizer (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ coordinateRegularizer (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    hscalar regularizer hregularizer point hpoint
  have hcoordinateForcing (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ coordinateForcing (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (hdensity point hpoint).mul (hscalar forcing hforcing point hpoint)
  have hshift (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ shift (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    change ContDiffWithinAt ℝ ∞
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
        (fderivWithin ℝ (lift ∘ patch.coordinates.parametrization)
          (closedUpperHalfSpace (0 : SpatialIndex)) other))
      (closedUpperHalfSpace (0 : SpatialIndex)) point
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp_contDiffWithinAt
      point ((hscalar lift hlift point hpoint).fderivWithin_right
        (uniqueDiffOn_closedUpperHalfSpace 0) (m := ∞) (by simp) hpoint.2)
  have hweak := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hsolution.1
  have hderivative (direction : SpatialIndex) :
      HasWeakDerivOn (ball patch.base reflectedRadius) direction
        (reflectedGraph 0) (reflectedGraph direction.succ) := by
    intro test htest hsupport htarget
    exact hweak test htest hsupport htarget direction
  have hplain : LocalWeakSol (ball patch.base reflectedRadius) operator.a operator.b operator.c
      reflectedSource (reflectedGraph 0) (fun direction => reflectedGraph direction.succ) :=
    (isLocalWeakSolution_iff_localWeakSol operator hsolution.1
      (Filter.EventuallyEq.rfl) (fun _ => Filter.EventuallyEq.rfl) (Filter.EventuallyEq.rfl)).mp hsolution
  have heven := even_ae_of_eq_evenExtension 0 patch.base patch.base_normal reflectedRadius hvalue
  have hsourceFormula := reflected_coordinateSource_eq data patch hradii graph reflectedGraph
    reflectedSource drift regularizer forcing lift hgradient hsource
  obtain ⟨representative, hrepresentative, hpartials, hsmooth⟩ :=
    BoundaryHigherRegularity.exists_smooth_representative_of_regularized_H1_solution
      operator hoperator htransport hzeroth patch.base patch.base_normal
      hunit hunitRep hrepH3 hh3Middle hmiddleSource hsourceH2 hh2Outer thirdCoefficients
      principal coefficient weight coordinateRegularizer coordinateForcing shift hprincipal
      hprincipalSmooth hprincipalPositive hmixed
      (fun point hpoint => hcoefficient point (hh2Subset hpoint))
      (fun point hpoint => hweight point (hh2Subset hpoint))
      (fun point hpoint => hcoordinateRegularizer point (hh2Subset hpoint))
      (fun point hpoint => hcoordinateForcing point (hh2Subset hpoint))
      (fun point hpoint => hshift point (hh2Subset hpoint))
      (fun point hpoint => coordinatePrincipal_symmetric (hpositive point (hh2Subset hpoint)))
      (fun point hpoint vector hvector => coordinatePrincipal_positive
        (hpositive point (hh2Subset hpoint)) vector hvector)
      (fun point _ => (hregularizerPositive (patch.coordinates.parametrization point)).ne')
      (reflectedGraph 0) reflectedSource (fun direction => reflectedGraph direction.succ)
      hderivative heven hsourceFormula hplain
  have hupperSubset : openUpperHalfBall (0 : SpatialIndex) patch.base unit ⊆
      ball patch.base reflectedRadius :=
    inter_subset_left.trans (ball_subset_ball (by dsimp only [unit]; linarith))
  have hvalueUpper := ae_restrict_of_ae_restrict_of_subset hupperSubset hvalue
  have hgradientUpper (direction : SpatialIndex) :=
    ae_restrict_of_ae_restrict_of_subset hupperSubset (hgradient direction)
  refine ⟨representative, ?_, ?_, hsmooth⟩
  · apply hrepresentative.trans
    filter_upwards [hvalueUpper,
      ae_restrict_mem (isOpen_openUpperHalfBall (0 : SpatialIndex) patch.base unit).measurableSet]
      with point hvaluePoint hpoint
    rw [hvaluePoint]
    exact signedExtension_of_nonneg 0 1 (graph 0) (show 0 < point 0 from hpoint.2).le
  · intro direction
    apply (hpartials direction).trans
    filter_upwards [hgradientUpper direction,
      ae_restrict_mem (isOpen_openUpperHalfBall (0 : SpatialIndex) patch.base unit).measurableSet]
      with point hgradientPoint hpoint
    rw [hgradientPoint]
    exact signedExtension_of_nonneg 0 (reflectionSign 0 direction)
      (graph direction.succ) (show 0 < point 0 from hpoint.2).le

theorem exists_smooth_representative_at_boundary_point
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
          ∀ coordinate ∈ ball patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
            ContDiffWithinAt ℝ ∞ representative (closedUpperHalfSpace (0 : SpatialIndex)) coordinate := by
  obtain ⟨patch, hcenter, radius, hradius, hradiusPatch, hinside, localGraph, _hgraph,
    hvalue, operator, ⟨hoperator⟩, htransport, hzeroth, hprincipal,
    reflectedGraph, reflectedSource, hsolution, hreflectedValue, hreflectedGradient,
    hreflectedSource, _hsecond⟩ :=
    exists_reflected_H2_at_boundary_point data hcompact hopen point hpoint endChart
      drift regularizer forcing lift hdrift.continuous hregularizer.continuous
      hforcing.continuous hlift function hequation
  have hhalfPositive : 0 < radius / 2 := half_pos hradius
  have hhalfRadius : radius / 2 < radius := half_lt_self hradius
  obtain ⟨representative, hrepresentative, _hpartials, hsmooth⟩ :=
    exists_smooth_representative_of_reflected_coordinate_solution data patch
      hhalfPositive (hhalfRadius.trans hradiusPatch) hhalfRadius.le (localGraph function)
      operator hoperator htransport hzeroth hprincipal reflectedGraph reflectedSource
      hsolution hreflectedValue hreflectedGradient drift regularizer forcing lift
      hdrift hregularizer hforcing hlift hregularizerPositive hreflectedSource
  let smallerRadius := (radius / 2) / 8
  have hsmallerPositive : 0 < smallerRadius := div_pos hhalfPositive (by norm_num)
  have hsmallerRadius : smallerRadius < radius := by dsimp only [smallerRadius]; linarith
  refine ⟨patch, hcenter, smallerRadius, hsmallerPositive, hsmallerRadius.trans hradiusPatch,
    ?_, representative, ?_, hsmooth⟩
  · intro coordinate hcoordinate
    exact hinside coordinate ⟨ball_subset_ball hsmallerRadius.le hcoordinate.1, hcoordinate.2⟩
  · exact hrepresentative.trans (ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ (ball_subset_ball hsmallerRadius.le)) (hvalue function))

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicBoundaryPDE
