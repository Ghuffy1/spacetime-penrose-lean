import JSPPenrose.SurfaceGroundState
import JSPPenrose.StabilityDivergenceGreen
import JSPPenrose.SurfaceAreaPositivity

/-!
The formal adjoint of the intrinsic surface drift operator is obtained by
negating its drift. Positive eigenfunctions of the two operators have the
same eigenvalue, and a positive supersolution gives the corresponding lower
bound by integration against the positive adjoint eigenfunction.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceDriftAdjointInstance0 : MeasurableSpace M := borel M
local instance surfaceDriftAdjointInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceDriftAdjointInstance2 : MeasurableSpace S := borel S
local instance surfaceDriftAdjointInstance3 : BorelSpace S := ⟨rfl⟩

omit [T2Space M] [T2Space S] [CompactSpace S] in
theorem surfaceDivergence_neg (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) (point : S) :
    surface.surfaceDivergence data (-field) point = -surface.surfaceDivergence data field point := by
  have hnegative := (surface.surfaceConnection data).isCovariantDerivativeOnUniv.smul_const
    (-1 : ℝ) (hfield.mdifferentiableAt (x := point) (by simp))
  simp only [neg_one_smul] at hnegative
  change LinearMap.trace ℝ (SurfaceTangent point)
    (surface.surfaceConnection data (-field) point).toLinearMap = _
  rw [hnegative]
  change LinearMap.trace ℝ (SurfaceTangent point)
    (-(surface.surfaceConnection data field point).toLinearMap) = _
  rw [map_neg]
  rfl

omit [T2Space M] [T2Space S] [CompactSpace S] in
theorem surfaceDriftOperator_continuous (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (field : SurfaceVectorField S) (function : S → ℝ)
    (hpotential : Continuous potential)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) :
    Continuous (surface.surfaceDriftOperator data potential field function) := by
  have hlaplacian : Continuous (surface.surfaceLaplacian data function) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data function) from
      fun point => surface.surfaceLaplacian_smoothAt data hfunction.contMDiffAt).continuous
  have hpairing : Continuous (fun point => surface.inducedMetric data point
      (field point) (surface.surfaceGradient data function point)) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ _ from fun point =>
      surface.contMDiffAt_inducedMetric_apply data hfield.contMDiffAt
        (surface.surfaceGradient_smoothAt data hfunction.contMDiffAt)).continuous
  have hdivergence : Continuous (surface.surfaceDivergence data field) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ _ from fun point =>
      surface.surfaceDivergence_smoothAt data hfield.contMDiffAt).continuous
  have hnorm : Continuous (fun point => surface.inducedMetric data point (field point) (field point)) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ _ from fun point =>
      surface.contMDiffAt_inducedMetric_apply data hfield.contMDiffAt hfield.contMDiffAt).continuous
  exact (hlaplacian.neg.add (continuous_const.mul hpairing)).add
    (((hpotential.add hdivergence).sub hnorm).mul hfunction.continuous)

theorem integral_surfaceDriftOperator_adjoint (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ) (field : SurfaceVectorField S)
    (first second : S → ℝ) (hpotential : Continuous potential)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second) :
    (∫ point, first point * surface.surfaceDriftOperator data potential field second point
      ∂surface.inducedAreaMeasure data) =
    ∫ point, second point * surface.surfaceDriftOperator data potential (-field) first point
      ∂surface.inducedAreaMeasure data := by
  let firstTerm := fun point => first point * surface.surfaceLaplacian data second point
  let secondTerm := fun point => second point * surface.surfaceLaplacian data first point
  let driftTerm := fun point => surface.surfaceVectorGreenIntegrand data field (first * second) point
  have hfirstTerm : Integrable firstTerm (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data (hfirst.continuous.mul
      (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data second) from
        fun point => surface.surfaceLaplacian_smoothAt data hsecond.contMDiffAt).continuous)
  have hsecondTerm : Integrable secondTerm (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data (hsecond.continuous.mul
      (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data first) from
        fun point => surface.surfaceLaplacian_smoothAt data hfirst.contMDiffAt).continuous)
  have hdriftTerm : Integrable driftTerm (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data
      (surface.surfaceVectorGreenIntegrand_continuous data hfield (hfirst.mul hsecond))
  have hfirstOperator : Integrable
      (fun point => first point * surface.surfaceDriftOperator data potential field second point)
      (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data (hfirst.continuous.mul
      (surface.surfaceDriftOperator_continuous data potential field second hpotential hfield hsecond))
  have hsecondOperator : Integrable
      (fun point => second point * surface.surfaceDriftOperator data potential (-field) first point)
      (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data (hsecond.continuous.mul
      (surface.surfaceDriftOperator_continuous data potential (-field) first
        hpotential hfield.neg_section hfirst))
  have hpointwise (point : S) :
      first point * surface.surfaceDriftOperator data potential field second point -
        second point * surface.surfaceDriftOperator data potential (-field) first point =
      -firstTerm point + secondTerm point + 2 * driftTerm point := by
    have hfirstPair := surface.inducedMetric_symmetric data point (field point)
      (surface.surfaceGradient data first point)
    have hsecondPair := surface.inducedMetric_symmetric data point (field point)
      (surface.surfaceGradient data second point)
    dsimp only [surfaceDriftOperator, firstTerm, secondTerm, driftTerm, surfaceVectorGreenIntegrand]
    rw [surface.surfaceDivergence_neg data field hfield point,
      mvfderiv_mul (hfirst.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp))]
    simp only [Pi.neg_apply, map_neg, _root_.neg_apply, neg_neg,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Pi.mul_apply, hfirstPair, hsecondPair, surface.surfaceGradient_pairing]
    ring
  have hintegral :
      (∫ point, first point * surface.surfaceDriftOperator data potential field second point
        ∂surface.inducedAreaMeasure data) -
        (∫ point, second point * surface.surfaceDriftOperator data potential (-field) first point
          ∂surface.inducedAreaMeasure data) = 0 := by
    rw [← integral_sub hfirstOperator hsecondOperator]
    simp_rw [hpointwise]
    erw [integral_add (hfirstTerm.neg.add hsecondTerm) (hdriftTerm.const_mul 2),
      integral_add hfirstTerm.neg hsecondTerm, integral_neg, integral_const_mul]
    have hlaplacian := surface.integral_surfaceLaplacian_symmetric data first second hfirst hsecond
    have hgreen := surface.integral_surfaceVectorGreenIntegrand_eq_zero data field (first * second)
      hfield (hfirst.mul hsecond)
    change -(∫ point, firstTerm point ∂surface.inducedAreaMeasure data) +
      (∫ point, secondTerm point ∂surface.inducedAreaMeasure data) +
        2 * (∫ point, driftTerm point ∂surface.inducedAreaMeasure data) = 0
    change (∫ point, firstTerm point ∂surface.inducedAreaMeasure data) =
      ∫ point, secondTerm point ∂surface.inducedAreaMeasure data at hlaplacian
    change (∫ point, driftTerm point ∂surface.inducedAreaMeasure data) = 0 at hgreen
    rw [hlaplacian, hgreen]
    ring
  exact sub_eq_zero.mp hintegral

theorem integral_positive_product [Nonempty S] (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (first second : S → ℝ)
    (hfirst : Continuous first) (hsecond : Continuous second)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    0 < ∫ point, first point * second point ∂surface.inducedAreaMeasure data := by
  let : Measure.IsOpenPosMeasure (surface.inducedAreaMeasure data) :=
    surface.inducedAreaMeasure_isOpenPosMeasure data
  obtain ⟨point⟩ := ‹Nonempty S›
  exact integral_pos_of_integrable_nonneg_ne_zero (hfirst.mul hsecond)
    (surface.continuous_integrable_inducedArea data (hfirst.mul hsecond))
    (fun other => (mul_pos (hfirstPositive other) (hsecondPositive other)).le)
    (mul_pos (hfirstPositive point) (hsecondPositive point)).ne'

theorem surfaceDrift_positive_eigenvalues_eq [Nonempty S] (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ) (field : SurfaceVectorField S)
    (first second : S → ℝ) (firstValue secondValue : ℝ) (hpotential : Continuous potential)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (hfirstEquation : ∀ point, surface.surfaceDriftOperator data potential field first point =
      firstValue * first point)
    (hsecondEquation : ∀ point, surface.surfaceDriftOperator data potential (-field) second point =
      secondValue * second point) : firstValue = secondValue := by
  have hidentity := surface.integral_surfaceDriftOperator_adjoint data potential field second first
    hpotential hfield hsecond hfirst
  simp_rw [hfirstEquation, hsecondEquation] at hidentity
  have hleft : (∫ point, second point * (firstValue * first point)
      ∂surface.inducedAreaMeasure data) = firstValue *
        ∫ point, first point * second point ∂surface.inducedAreaMeasure data := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring
  have hright : (∫ point, first point * (secondValue * second point)
      ∂surface.inducedAreaMeasure data) = secondValue *
        ∫ point, first point * second point ∂surface.inducedAreaMeasure data := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring
  rw [hleft, hright] at hidentity
  exact mul_right_cancel₀ (surface.integral_positive_product data first second
    hfirst.continuous hsecond.continuous hfirstPositive hsecondPositive).ne' hidentity

theorem surfaceDrift_eigenvalue_ge_of_positive_supersolution [Nonempty S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (field : SurfaceVectorField S) (supersolution adjoint : S → ℝ)
    (lowerBound eigenvalue : ℝ) (hpotential : Continuous potential)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hsupersolution : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ supersolution)
    (hadjoint : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ adjoint)
    (hpositive : ∀ point, 0 < supersolution point) (hadjointPositive : ∀ point, 0 < adjoint point)
    (hsuper : ∀ point, lowerBound * supersolution point ≤
      surface.surfaceDriftOperator data potential field supersolution point)
    (hequation : ∀ point, surface.surfaceDriftOperator data potential (-field) adjoint point =
      eigenvalue * adjoint point) : lowerBound ≤ eigenvalue := by
  have hleft : Integrable (fun point => lowerBound * (supersolution point * adjoint point))
      (surface.inducedAreaMeasure data) :=
    (surface.continuous_integrable_inducedArea data
      (hsupersolution.continuous.mul hadjoint.continuous)).const_mul lowerBound
  have hright : Integrable (fun point => adjoint point *
      surface.surfaceDriftOperator data potential field supersolution point)
      (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data (hadjoint.continuous.mul
      (surface.surfaceDriftOperator_continuous data potential field supersolution
        hpotential hfield hsupersolution))
  have hbound := integral_mono hleft hright (fun point => by
    have h := mul_le_mul_of_nonneg_left (hsuper point) (hadjointPositive point).le
    nlinarith)
  rw [integral_const_mul,
    surface.integral_surfaceDriftOperator_adjoint data potential field adjoint supersolution
      hpotential hfield hadjoint hsupersolution] at hbound
  simp_rw [hequation] at hbound
  have hfactor : (∫ point, supersolution point * (eigenvalue * adjoint point)
      ∂surface.inducedAreaMeasure data) = eigenvalue *
        ∫ point, supersolution point * adjoint point ∂surface.inducedAreaMeasure data := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring
  rw [hfactor] at hbound
  exact (mul_le_mul_iff_left₀ (surface.integral_positive_product data supersolution adjoint
    hsupersolution.continuous hadjoint.continuous hpositive hadjointPositive)).mp hbound

end

end JSPPenrose.EmbeddedSurface
