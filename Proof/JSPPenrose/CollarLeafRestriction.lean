import JSPPenrose.CollarScalarCurvature
import JSPPenrose.CollarMomentum
import JSPPenrose.BoundaryModel
import JSPPenrose.SurfaceCurvatureCoordinates
import JSPPenrose.SurfaceCovectorDivergence

/-!
Restriction of the actual collar coordinate calculus to a fixed-time
two-dimensional leaf. All leaf operators use the existing surface formulas.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section
set_option maxHeartbeats 620000

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def leafInclusion (time : ℝ) (point : SurfacePoint) : SpatialPoint :=
  BoundaryModel.inclusion point + time • spatialDirection 0

def leafRestriction (time : ℝ) {F : Type*} (function : SpatialPoint → F) : SurfacePoint → F :=
  function ∘ leafInclusion time

@[simp] theorem leafInclusion_zero (time : ℝ) (point : SurfacePoint) :
    leafInclusion time point 0 = time := by
  simp [leafInclusion, BoundaryModel.inclusion_zero, spatialDirection]

@[simp] theorem leafInclusion_succ (time : ℝ) (point : SurfacePoint) (index : Fin 2) :
    leafInclusion time point index.succ = point index := by
  simp [leafInclusion, BoundaryModel.inclusion_succ, spatialDirection]

theorem leafInclusion_hasFDerivAt (time : ℝ) (point : SurfacePoint) :
    HasFDerivAt (leafInclusion time) BoundaryModel.inclusion point :=
  BoundaryModel.inclusion.hasFDerivAt.add_const _

theorem leafInclusion_contDiff (time : ℝ) : ContDiff ℝ ∞ (leafInclusion time) :=
  BoundaryModel.inclusion.contDiff.add contDiff_const

theorem leafInclusion_direction (index : Fin 2) :
    BoundaryModel.inclusion (SurfaceCalculus.direction index) = spatialDirection index.succ := by
  ext coordinate
  refine Fin.cases ?_ (fun coordinate => ?_) coordinate
  · simp [BoundaryModel.inclusion_zero, spatialDirection]
  · simp [BoundaryModel.inclusion_succ, SurfaceCalculus.direction, spatialDirection]

theorem partialDerivative_leafRestriction {function : SpatialPoint → ℝ} {time : ℝ} {point : SurfacePoint}
    (hfunction : DifferentiableAt ℝ function (leafInclusion time point)) (index : Fin 2) :
    SurfaceCalculus.partialDerivative index (leafRestriction time function) point =
      partialDerivative index.succ function (leafInclusion time point) := by
  have hderivative := hfunction.hasFDerivAt.comp point (leafInclusion_hasFDerivAt time point)
  change HasFDerivAt (leafRestriction time function)
    ((fderiv ℝ function (leafInclusion time point)).comp BoundaryModel.inclusion) point at hderivative
  unfold SurfaceCalculus.partialDerivative partialDerivative
  rw [hderivative.fderiv, ContinuousLinearMap.comp_apply, leafInclusion_direction]

theorem partialDerivative_leafRestriction_twice {function : SpatialPoint → ℝ}
    {time : ℝ} {point : SurfacePoint}
    (hfunction : ContDiffAt ℝ ∞ function (leafInclusion time point)) (first second : Fin 2) :
    SurfaceCalculus.partialDerivative first
      (SurfaceCalculus.partialDerivative second (leafRestriction time function)) point =
      partialDerivative first.succ (partialDerivative second.succ function) (leafInclusion time point) := by
  have hnear : ∀ᶠ other in 𝓝 (leafInclusion time point), DifferentiableAt ℝ function other :=
    ((hfunction.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have hrestriction : SurfaceCalculus.partialDerivative second (leafRestriction time function)
      =ᶠ[𝓝 point] leafRestriction time (partialDerivative second.succ function) := by
    filter_upwards [(leafInclusion_contDiff time).continuous.continuousAt.eventually hnear] with other hother
    exact partialDerivative_leafRestriction hother second
  have hpartial : DifferentiableAt ℝ (partialDerivative second.succ function) (leafInclusion time point) :=
    ((hfunction.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  calc
    _ = SurfaceCalculus.partialDerivative first (leafRestriction time (partialDerivative second.succ function)) point :=
      congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (SurfaceCalculus.direction first))
        (hrestriction.fderiv_eq (𝕜 := ℝ))
    _ = _ := partialDerivative_leafRestriction hpartial first

theorem leafChristoffel_eq_surface {leaf : LeafMetricField} {time : ℝ} {point : SurfacePoint}
    (hleaf : DifferentiableAt ℝ leaf (leafInclusion time point)) (upper first second : Fin 2) :
    leafChristoffel leaf (leafInclusion time point) upper first second =
      SurfaceCalculus.coordinateChristoffel (leafRestriction time leaf) point upper first second := by
  have hentry (row column : Fin 2) :=
    (SurfaceCalculus.entryMap row column).differentiableAt.comp (leafInclusion time point) hleaf
  unfold leafChristoffel SurfaceCalculus.coordinateChristoffel
  have hh (i a b : Fin 2) : SurfaceCalculus.partialDerivative i
      (fun z => leafRestriction time leaf z a b) point =
      partialDerivative i.succ (fun z => leaf z a b) (leafInclusion time point) :=
    partialDerivative_leafRestriction (hentry a b) i
  simp only [hh]
  rfl

theorem leafLaplacian_eq_surface {leaf : LeafMetricField} {function : SpatialPoint → ℝ}
    {time : ℝ} {point : SurfacePoint}
    (hleaf : DifferentiableAt ℝ leaf (leafInclusion time point))
    (hfunction : ContDiffAt ℝ ∞ function (leafInclusion time point)) :
    leafLaplacian leaf function (leafInclusion time point) =
      SurfaceCalculus.coordinateLaplacian (leafRestriction time leaf) (leafRestriction time function) point := by
  unfold leafLaplacian SurfaceCalculus.coordinateLaplacian SurfaceCalculus.coordinateHessian
  simp_rw [partialDerivative_leafRestriction_twice hfunction,
    partialDerivative_leafRestriction (hfunction.differentiableAt (by simp)),
    ← leafChristoffel_eq_surface hleaf]
  rfl

theorem leafCovectorDivergence_eq_surface {leaf : LeafMetricField} {mixed : LeafCovectorField}
    {time : ℝ} {point : SurfacePoint}
    (hleaf : DifferentiableAt ℝ leaf (leafInclusion time point))
    (hmixed : DifferentiableAt ℝ mixed (leafInclusion time point)) :
    leafCovectorDivergence leaf mixed (leafInclusion time point) =
      SurfaceCalculus.covectorDivergence (leafRestriction time leaf) (leafRestriction time mixed) point := by
  have hmixedEntry (index : Fin 2) :=
    (ContinuousLinearMap.proj index : (Fin 2 → ℝ) →L[ℝ] ℝ).differentiableAt.comp
      (leafInclusion time point) hmixed
  unfold leafCovectorDivergence SurfaceCalculus.covectorDivergence
  have hh (i a : Fin 2) : SurfaceCalculus.partialDerivative i
      (fun z => leafRestriction time mixed z a) point =
      partialDerivative i.succ (fun z => mixed z a) (leafInclusion time point) :=
    partialDerivative_leafRestriction (hmixedEntry a) i
  simp only [hh, ← leafChristoffel_eq_surface hleaf]
  rfl

theorem leafChristoffelDerivative_eq_surface {leaf : LeafMetricField} {time : ℝ} {point : SurfacePoint}
    (hleaf : ContDiffAt ℝ ∞ leaf (leafInclusion time point))
    (hdet : (leaf (leafInclusion time point)).det ≠ 0) (direction upper first second : Fin 2) :
    SurfaceCalculus.partialDerivative direction
        (fun other => SurfaceCalculus.coordinateChristoffel (leafRestriction time leaf) other upper first second) point =
      leafChristoffelDerivativeJet (leaf (leafInclusion time point))
        (fun index => leafPartial index leaf (leafInclusion time point))
        (fun first second => leafPartial first (leafPartial second leaf) (leafInclusion time point))
        direction upper first second := by
  let metric := leafRestriction time leaf
  have hmetric : ContDiffAt ℝ ∞ metric point :=
    hleaf.comp point (leafInclusion_contDiff time).contDiffAt
  have hentryOriginal (row column : Fin 2) : ContDiffAt ℝ ∞
      (fun other => leaf other row column) (leafInclusion time point) :=
    (SurfaceCalculus.entryMap row column).contDiff.contDiffAt.comp (leafInclusion time point) hleaf
  have hinverse (row column : Fin 2) : DifferentiableAt ℝ (fun other => (metric other)⁻¹ row column) point :=
    ((SurfaceCalculus.entryMap row column).contDiff.contDiffAt.comp point
      (SurfaceCalculus.inverse_contDiffAt hmetric hdet)).differentiableAt (by simp)
  have hpartial (index row column : Fin 2) : DifferentiableAt ℝ
      (SurfaceCalculus.partialDerivative index (fun other => metric other row column)) point :=
    ((((SurfaceCalculus.entryMap row column).contDiff.contDiffAt.comp point hmetric).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  let bracket := fun lower other =>
    SurfaceCalculus.partialDerivative first (fun x => metric x lower second) other +
      SurfaceCalculus.partialDerivative second (fun x => metric x first lower) other -
      SurfaceCalculus.partialDerivative lower (fun x => metric x first second) other
  have hbracket (lower : Fin 2) : DifferentiableAt ℝ (bracket lower) point :=
    ((hpartial first lower second).add (hpartial second first lower)).sub (hpartial lower first second)
  have hsum := DifferentiableAt.fun_sum (u := Finset.univ)
    (fun lower _ => (hinverse upper lower).mul (hbracket lower))
  have hscale := congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (SurfaceCalculus.direction direction))
    (fderiv_const_mul hsum (1 / 2 : ℝ))
  have hdivision : SurfaceCalculus.partialDerivative direction
      (fun other => SurfaceCalculus.coordinateChristoffel metric other upper first second) point =
    (1 / 2 : ℝ) * SurfaceCalculus.partialDerivative direction
      (fun other => ∑ lower, (metric other)⁻¹ upper lower * bracket lower other) point := by
    simpa only [SurfaceCalculus.coordinateChristoffel, SurfaceCalculus.partialDerivative,
      div_eq_mul_inv, one_mul, mul_comm, _root_.smul_apply, smul_eq_mul, bracket] using! hscale
  erw [hdivision, SurfaceCalculus.partialDerivative_sum Finset.univ
    (fun lower _ => (hinverse upper lower).mul (hbracket lower))]
  unfold leafChristoffelDerivativeJet
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro lower _
  erw [SurfaceCalculus.partialDerivative_mul (hinverse upper lower) (hbracket lower),
    SurfaceCalculus.partialDerivative_inverse_entry hmetric hdet]
  have hbracketDerivative := congrArg
    (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (SurfaceCalculus.direction direction))
    (fderiv_fun_sub
      ((hpartial first lower second).add (hpartial second first lower)) (hpartial lower first second))
  change SurfaceCalculus.partialDerivative direction (bracket lower) point =
    SurfaceCalculus.partialDerivative direction
      (fun other => SurfaceCalculus.partialDerivative first (fun x => metric x lower second) other +
        SurfaceCalculus.partialDerivative second (fun x => metric x first lower) other) point -
      SurfaceCalculus.partialDerivative direction
        (SurfaceCalculus.partialDerivative lower (fun x => metric x first second)) point at hbracketDerivative
  have hbracketAdd := congrArg
    (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (SurfaceCalculus.direction direction))
    (fderiv_fun_add (hpartial first lower second) (hpartial second first lower))
  change SurfaceCalculus.partialDerivative direction
      (fun other => SurfaceCalculus.partialDerivative first (fun x => metric x lower second) other +
        SurfaceCalculus.partialDerivative second (fun x => metric x first lower) other) point =
    SurfaceCalculus.partialDerivative direction
        (SurfaceCalculus.partialDerivative first (fun x => metric x lower second)) point +
      SurfaceCalculus.partialDerivative direction
        (SurfaceCalculus.partialDerivative second (fun x => metric x first lower)) point at hbracketAdd
  rw [hbracketAdd] at hbracketDerivative
  erw [hbracketDerivative]
  simp only [bracket, metric]
  have hh (i j a b : Fin 2) : SurfaceCalculus.partialDerivative i
      (SurfaceCalculus.partialDerivative j (fun z => leafRestriction time leaf z a b)) point =
      partialDerivative i.succ (partialDerivative j.succ (fun z => leaf z a b)) (leafInclusion time point) :=
    partialDerivative_leafRestriction_twice (hentryOriginal a b) i j
  have hd (i a b : Fin 2) : SurfaceCalculus.partialDerivative i
      (fun z => leafRestriction time leaf z a b) point =
      partialDerivative i.succ (fun z => leaf z a b) (leafInclusion time point) :=
    partialDerivative_leafRestriction ((hentryOriginal a b).differentiableAt (by simp)) i
  simp only [hh,hd]
  rw [one_div, ← div_eq_inv_mul]
  rfl

theorem leafChristoffel_symmetric (leaf : LeafMetricField)
    (hsymmetric : ∀ point first second, leaf point first second = leaf point second first)
    (point : SpatialPoint) (upper first second : Fin 2) :
    leafChristoffel leaf point upper first second = leafChristoffel leaf point upper second first := by
  have hfirst : (fun other => leaf other first second) = (fun other => leaf other second first) :=
    funext (fun other => hsymmetric other first second)
  have hfirstLower (lower : Fin 2) :
      (fun other => leaf other first lower) = (fun other => leaf other lower first) :=
    funext (fun other => hsymmetric other first lower)
  have hsecondLower (lower : Fin 2) :
      (fun other => leaf other second lower) = (fun other => leaf other lower second) :=
    funext (fun other => hsymmetric other second lower)
  unfold leafChristoffel
  rw [hfirst]
  congr 1
  apply Finset.sum_congr rfl
  intro lower _
  rw [hfirstLower lower, hsecondLower lower]
  ring

theorem leafChristoffelDerivative_symmetric {leaf : LeafMetricField} {time : ℝ} {point : SurfacePoint}
    (hleaf : ContDiffAt ℝ ∞ leaf (leafInclusion time point))
    (hdet : (leaf (leafInclusion time point)).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first)
    (direction upper first second : Fin 2) :
    leafChristoffelDerivativeJet (leaf (leafInclusion time point))
        (fun index => leafPartial index leaf (leafInclusion time point))
        (fun first second => leafPartial first (leafPartial second leaf) (leafInclusion time point))
        direction upper first second =
      leafChristoffelDerivativeJet (leaf (leafInclusion time point))
        (fun index => leafPartial index leaf (leafInclusion time point))
        (fun first second => leafPartial first (leafPartial second leaf) (leafInclusion time point))
        direction upper second first := by
  have hfunctions :
      (fun other => SurfaceCalculus.coordinateChristoffel (leafRestriction time leaf) other upper first second) =
      (fun other => SurfaceCalculus.coordinateChristoffel (leafRestriction time leaf) other upper second first) := by
    funext other
    unfold SurfaceCalculus.coordinateChristoffel
    have hmetric (row column : Fin 2) :
        (fun x => leafRestriction time leaf x row column) =
          (fun x => leafRestriction time leaf x column row) :=
      funext (fun x => hsymmetric (leafInclusion time x) row column)
    congr 1
    apply Finset.sum_congr rfl
    intro lower _
    rw [hmetric first lower, hmetric second lower, hmetric first second]
    ring
  rw [← leafChristoffelDerivative_eq_surface hleaf hdet,
    ← leafChristoffelDerivative_eq_surface hleaf hdet, hfunctions]

theorem leaf_scalar_conventions_equal (inverse : LeafMatrix)
    (connection : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (derivative : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hconnection : ∀ upper first second, connection upper first second = connection upper second first)
    (hderivative : ∀ direction upper first second,
      derivative direction upper first second = derivative direction upper second first) :
    (∑ first, ∑ second, inverse first second *
      ((∑ upper, (derivative upper upper first second - derivative second upper first upper)) +
        ∑ upper, ∑ middle,
          (connection upper upper middle * connection middle first second -
            connection upper second middle * connection middle first upper))) =
    ∑ first, ∑ second, inverse first second *
      ∑ upper, (derivative upper upper second first - derivative second upper upper first +
        ∑ middle, (connection middle second first * connection upper upper middle -
          connection middle upper first * connection upper second middle)) := by
  simp only [Fin.sum_univ_succ]
  simp only [hconnection, hderivative]
  ring

theorem leafScalarCurvature_eq_surface {leaf : LeafMetricField} {time : ℝ} {point : SurfacePoint}
    (hleaf : ContDiffAt ℝ ∞ leaf (leafInclusion time point))
    (hdet : (leaf (leafInclusion time point)).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first) :
    leafScalarCurvature leaf (leafInclusion time point) =
      SurfaceCalculus.coordinateScalarCurvature (leafRestriction time leaf) point := by
  unfold leafScalarCurvature leafScalarCurvatureJet SurfaceCalculus.coordinateScalarCurvature
    SurfaceCalculus.coordinateRicci SurfaceCalculus.coordinateRiemann
  simp_rw [leafChristoffelDerivative_eq_surface hleaf hdet,
    ← leafChristoffel_eq_surface (hleaf.differentiableAt (by simp))]
  change (∑ first, ∑ second, (leaf (leafInclusion time point))⁻¹ first second *
      ((∑ upper, (leafChristoffelDerivativeJet (leaf (leafInclusion time point))
          (fun index => leafPartial index leaf (leafInclusion time point))
          (fun first second => leafPartial first (leafPartial second leaf) (leafInclusion time point))
          upper upper first second -
        leafChristoffelDerivativeJet (leaf (leafInclusion time point))
          (fun index => leafPartial index leaf (leafInclusion time point))
          (fun first second => leafPartial first (leafPartial second leaf) (leafInclusion time point))
          second upper first upper)) +
        ∑ upper, ∑ middle,
          (leafChristoffel leaf (leafInclusion time point) upper upper middle *
              leafChristoffel leaf (leafInclusion time point) middle first second -
            leafChristoffel leaf (leafInclusion time point) upper second middle *
              leafChristoffel leaf (leafInclusion time point) middle first upper))) = _
  exact leaf_scalar_conventions_equal _ _ _
    (leafChristoffel_symmetric leaf hsymmetric (leafInclusion time point))
    (leafChristoffelDerivative_symmetric hleaf hdet hsymmetric)

end

end JSPPenrose.CollarCoordinates
