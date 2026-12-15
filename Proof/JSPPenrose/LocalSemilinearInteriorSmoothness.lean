module

public import JSPPenrose.SemilinearInteriorSmoothness
public import JSPPenrose.ScalarCoefficientExtension

/-!
The local form of the interior smoothness theorem constructs the bounded
smooth principal extension from the actual positive definite matrix.
Every coefficient equality is used inside the original open ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.InteriorSobolevAlgebra

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.WeakRegularizedSource

theorem contDiffOn_infty_of_local_C2_regularized_solution
    (principal coefficient : TensorField)
    (weight regularizer forcing function : SpatialPoint → ℝ) (shift : SpatialPoint → SpatialPoint)
    (base : SpatialPoint) {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (hprincipalSmooth : ∀ point ∈ ball base outerRadius, ContDiffAt ℝ ∞ principal point)
    (hprincipalSymmetric : ∀ point ∈ ball base outerRadius,
      (Elliptic.matrixCLM (principal point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hprincipalPositive : ∀ point ∈ ball base outerRadius, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < ⟪Elliptic.matrixCLM (principal point) vector, vector⟫)
    (hcoefficient : ∀ point ∈ ball base outerRadius, ContDiffAt ℝ ∞ coefficient point)
    (hweight : ∀ point ∈ ball base outerRadius, ContDiffAt ℝ ∞ weight point)
    (hregularizer : ∀ point ∈ ball base outerRadius, ContDiffAt ℝ ∞ regularizer point)
    (hforcing : ∀ point ∈ ball base outerRadius, ContDiffAt ℝ ∞ forcing point)
    (hshift : ∀ point ∈ ball base outerRadius, ContDiffAt ℝ ∞ shift point)
    (hfunction : ContDiffOn ℝ 2 function (ball base outerRadius))
    (hpositive : ∀ point ∈ ball base outerRadius, ∀ vector : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hnonzero : ∀ point ∈ ball base outerRadius, regularizer point ≠ 0)
    (hsolution : LocalWeakSol (ball base outerRadius) principal (fun _ _ => 0) (fun _ => 0)
      (fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
        (WithLp.toLp 2 (fun index => partialD index function point) + shift point)
        (regularizer point) + forcing point)
      function (fun index => partialD index function)) :
    ContDiffOn ℝ ∞ function (ball base radius) := by
  let intermediate := (radius + outerRadius) / 2
  have hradiusIntermediate : radius < intermediate := by dsimp only [intermediate]; linarith
  have hintermediateOuter : intermediate < outerRadius := by dsimp only [intermediate]; linarith
  have hclosed : closedBall base intermediate ⊆ ball base outerRadius := closedBall_subset_ball hintermediateOuter
  obtain ⟨matrix, neighborhood, ellipticity, bounds, hsmooth, _hsupport, _hopen, hneighborhood,
      _hclosureCompact, _hclosureDomain, hmatrix, _hellipticity, helliptic, hboundsNonnegative, hbounds⟩ :=
    Elliptic.exists_smooth_uniformlyElliptic_matrix_extension principal
      (closedBall base intermediate) (ball base outerRadius) (isCompact_closedBall base intermediate)
      ⟨base, mem_closedBall_self (hradius.trans hradiusIntermediate).le⟩ isOpen_ball hclosed
      hprincipalSmooth hprincipalSymmetric hprincipalPositive
  let operator := Elliptic.fullOpOfMatrixExtension matrix hsmooth ellipticity helliptic bounds hboundsNonnegative hbounds
  have hoperator (order : ℕ) : IsCkCoeff operator.toEllipticCoeff order :=
    isCkCoeff_of_smooth_matrix operator.toEllipticCoeff matrix rfl hsmooth bounds hboundsNonnegative hbounds order
  let actualSource := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point))
    (WithLp.toLp 2 (fun index => partialD index function point) + shift point)
    (regularizer point) + forcing point
  have hrestricted : LocalWeakSol (ball base intermediate) principal (fun _ _ => 0) (fun _ => 0)
      actualSource function (fun index => partialD index function) := by
    intro test htest hsupport htarget
    have hsubset : ball base intermediate ⊆ ball base outerRadius := ball_subset_ball hintermediateOuter.le
    have hplain (value : SpatialPoint → ℝ) :
        (∫ point in ball base intermediate, value point * test point) =
          ∫ point in ball base outerRadius, value point * test point :=
      WeakComparison.setIntegral_eq_on_larger_domain hsubset _ (fun point hp => by
        rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (htarget hs)), mul_zero])
    have hpartial (value : SpatialPoint → ℝ) (direction : SpatialIndex) :
        (∫ point in ball base intermediate, value point * partialD direction test point) =
          ∫ point in ball base outerRadius, value point * partialD direction test point :=
      WeakComparison.setIntegral_eq_on_larger_domain hsubset _ (fun point hp => by
        rw [show partialD direction test point = 0 from image_eq_zero_of_notMem_tsupport
          (fun hs => hp (htarget (tsupport_partialD_subset direction test hs))), mul_zero])
    simp_rw [hpartial, hplain]
    exact hsolution test htest hsupport (htarget.trans hsubset)
  have hweak : LocalWeakSol (ball base intermediate) operator.a operator.b operator.c
      actualSource function (fun index => partialD index function) := by
    change LocalWeakSol (ball base intermediate) matrix (fun _ _ => 0) (fun _ => 0)
      actualSource function (fun index => partialD index function)
    exact JSPPenrose.localWeakSol_congr_principal_source isOpen_ball.measurableSet principal matrix
      actualSource actualSource function (fun index => partialD index function)
      (fun point hp => (hmatrix (hneighborhood (ball_subset_closedBall hp))).symm)
      (fun _ _ => rfl) hrestricted
  exact contDiffOn_infty_of_C2_regularized_solution operator hoperator rfl rfl base hradius hradiusIntermediate
    coefficient weight regularizer forcing function shift
    (fun point hp => hcoefficient point (hclosed hp))
    (fun point hp => hweight point (hclosed hp))
    (fun point hp => hregularizer point (hclosed hp))
    (fun point hp => hforcing point (hclosed hp))
    (fun point hp => hshift point (hclosed hp))
    (hfunction.mono (ball_subset_ball hintermediateOuter.le))
    (fun point hp => hpositive point (hclosed hp)) (fun point hp => hnonzero point (hclosed hp)) hweak

end

end JSPPenrose.InteriorSobolevAlgebra
