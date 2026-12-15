module

public import JSPPenrose.CampanatoOneStep
public import JSPPenrose.HessianRescaling

/-!
The actual comparison excess step applies at every center and positive
radius through quadratic normalization. The numerical constants are
independent of the center and radius.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

theorem exists_scaled_comparison_excess_step
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ harmonicConstant ≥ (0 : ℝ), ∃ correctionConstant ≥ (0 : ℝ),
      ∀ (coefficient : TensorField) (matrix : CovariantTensor) (function source : SpatialPoint → ℝ)
      (center : SpatialPoint) {scale : ℝ}, 0 < scale →
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      (∀ point ∈ closedBall center (scale * 2), ContDiffAt ℝ (⊤ : ℕ∞) coefficient point) →
      (∀ point ∈ closedBall center (scale * 2), ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall center (scale * 2), ContDiffAt ℝ (⊤ : ℕ∞) source point) →
      (∀ point ∈ closedBall center (scale * 2), principalValue coefficient function point = source point) →
      ∀ coefficientOscillation sourceOscillation : ℝ,
      0 ≤ coefficientOscillation → 0 ≤ sourceOscillation →
      (∀ point ∈ closedBall center (scale * 2), ∀ row column,
        |coefficient point row column - matrix row column| ≤ coefficientOscillation) →
      (∀ point ∈ closedBall center (scale * 2),
        |source point - source center| ≤ sourceOscillation) →
      ∀ (reference : CovariantTensor) {ratio : ℝ}, 0 < ratio → ratio < 1 / 2 →
      ∃ improvedReference : CovariantTensor,
      (∫ point in closedBall center (scale * (ratio / 4096)),
        hessianExcessSquare function improvedReference point) ≤
        4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) *
          (∫ point in closedBall center (scale * 2), hessianExcessSquare function reference point) +
        (4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) + 2) *
          correctionConstant *
          (2 * sourceOscillation ^ 2 * volume.real (closedBall center (scale * 2)) +
            18 * coefficientOscillation ^ 2 *
              (∫ point in closedBall center (scale * 2), hessianSquare function point)) := by
  obtain ⟨harmonicConstant, hharmonicConstant, correctionConstant, hcorrectionConstant, hstep⟩ :=
    exists_constant_comparison_excess_step ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨harmonicConstant, hharmonicConstant, correctionConstant, hcorrectionConstant, ?_⟩
  intro coefficient matrix function source center scale hscale hentries hclose hcoercive hoperator hsymmetric
    hcoefficient hfunction hsource hequation coefficientOscillation sourceOscillation
    hcoefficientOscillation hsourceOscillation hcoefficientBound hsourceBound reference ratio hratio hratioSmall
  let scaledCoefficient : TensorField := fun point => coefficient (center + scale • point)
  let scaledSource : SpatialPoint → ℝ := fun point => source (center + scale • point)
  let scaledFunction := hessianRescale function center scale
  have hmap (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      center + scale • point ∈ closedBall center (scale * 2) := by
    rw [← image_closedBall_affine_rescale center hscale 2]
    exact mem_image_of_mem _ hpoint
  have hscaledCoefficient (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) scaledCoefficient point :=
    (hcoefficient _ (hmap point hpoint)).comp point
      (contDiffAt_const.add (contDiffAt_id.const_smul scale))
  have hscaledSource (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) scaledSource point :=
    (hsource _ (hmap point hpoint)).comp point
      (contDiffAt_const.add (contDiffAt_id.const_smul scale))
  have hscaledFunction (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) scaledFunction point :=
    hessianRescale_contDiffAt function center scale point (hfunction _ (hmap point hpoint))
  have hscaledEquation (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      principalValue scaledCoefficient scaledFunction point = scaledSource point := by
    rw [hessianRescale_principal coefficient function center hscale point
      ((hfunction _ (hmap point hpoint)).of_le (by simp))]
    exact hequation _ (hmap point hpoint)
  obtain ⟨improvedReference, hestimate⟩ :=
    hstep scaledCoefficient matrix scaledFunction scaledSource hentries hclose hcoercive hoperator hsymmetric
      hscaledCoefficient hscaledFunction hscaledSource hscaledEquation coefficientOscillation sourceOscillation
      hcoefficientOscillation hsourceOscillation
      (fun point hpoint => hcoefficientBound _ (hmap point hpoint))
      (fun point hpoint => by
        simpa only [scaledSource, smul_zero, add_zero] using hsourceBound _ (hmap point hpoint))
      reference hratio hratioSmall
  have hinnerSubset : closedBall center (scale * (ratio / 4096)) ⊆ closedBall center (scale * 2) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (by linarith) hscale.le)
  have hinner := hessianRescale_excess_integral function center hscale improvedReference (ratio / 4096)
    (fun point hpoint => (hfunction point (hinnerSubset hpoint)).of_le (by simp))
  have houter := hessianRescale_excess_integral function center hscale reference 2
    (fun point hpoint => (hfunction point hpoint).of_le (by simp))
  have hhessian : (∫ point in closedBall (0 : SpatialPoint) 2, hessianSquare scaledFunction point) =
      (scale ^ 3)⁻¹ * (∫ point in closedBall center (scale * 2), hessianSquare function point) := by
    have h := hessianRescale_excess_integral function center hscale 0 2
      (fun point hpoint => (hfunction point hpoint).of_le (by simp))
    simpa only [hessianExcessSquare, Matrix.zero_apply, sub_zero, hessianSquare] using h
  have hvolume : volume.real (closedBall (0 : SpatialPoint) 2) =
      (scale ^ 3)⁻¹ * volume.real (closedBall center (scale * 2)) := by
    have h := integral_closedBall_affine_rescale (fun _ : SpatialPoint => (1 : ℝ)) center hscale 2
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  change (∫ point in closedBall (0 : SpatialPoint) (ratio / 4096),
      hessianExcessSquare (hessianRescale function center scale) improvedReference point) ≤ _ at hestimate
  rw [hinner, houter, hhessian, hvolume] at hestimate
  refine ⟨improvedReference, ?_⟩
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr (pow_pos hscale 3))).mp
  calc
    _ ≤ 4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) *
          ((scale ^ 3)⁻¹ * (∫ point in closedBall center (scale * 2),
            hessianExcessSquare function reference point)) +
        (4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) + 2) *
          correctionConstant *
          (2 * sourceOscillation ^ 2 * ((scale ^ 3)⁻¹ * volume.real (closedBall center (scale * 2))) +
            18 * coefficientOscillation ^ 2 * ((scale ^ 3)⁻¹ *
              (∫ point in closedBall center (scale * 2), hessianSquare function point))) := hestimate
    _ = _ := by ring

end

end JSPPenrose.CompactFlatHessian
