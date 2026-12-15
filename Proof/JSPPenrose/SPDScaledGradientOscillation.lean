module
public import JSPPenrose.SPDGradientOscillation
public import PoissonPorts.ScaledGradientOscillation

/-! Gradient excess decay for arbitrary uniformly elliptic constant matrices. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise
theorem exists_uniform_spd_scaled_gradient_oscillation
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ)
      (center : SpatialPoint) {scale : ℝ}, 0 < scale →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM matrix vector) vector) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (∀ point ∈ closedBall center (scale * 2), ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall center (scale * 2), principalValue (fun _ => matrix) function point = 0) →
      ∀ (reference : SpatialPoint) {ratio : ℝ}, 0 ≤ ratio → ratio < 1 / 2 →
      (∫ point in closedBall center (scale * ratio),
        gradientExcessSquare function (gradient function center) point) ≤
        constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) *
          (∫ point in closedBall center (scale * 2), gradientExcessSquare function reference point) := by
  obtain ⟨constant, hconstant, hoscillation⟩ :=
    exists_uniform_spd_constant_gradient_oscillation ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨constant, hconstant, ?_⟩
  intro matrix function center scale hscale hcoercive hoperator hsmooth hequation
    reference ratio hratio hratioSmall
  have hmap (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      center + scale • point ∈ closedBall center (scale * 2) := by
    rw [← image_closedBall_affine_rescale center hscale 2]
    exact mem_image_of_mem _ hpoint
  have hscaledSmooth (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) (gradientRescale function center scale) point :=
    gradientRescale_contDiffAt function center scale point (hsmooth _ (hmap point hpoint))
  have hscaledEquation (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      principalValue (fun _ => matrix) (gradientRescale function center scale) point = 0 := by
    rw [gradientRescale_principal matrix function center hscale point
      ((hsmooth _ (hmap point hpoint)).of_le (by simp)), hequation _ (hmap point hpoint), mul_zero]
  have hcenter : gradient (gradientRescale function center scale) 0 = gradient function center := by
    simpa only [smul_zero, add_zero] using gradientRescale_gradient function center hscale 0
  have hosc := hoscillation matrix (gradientRescale function center scale) hcoercive hoperator hscaledSmooth hscaledEquation reference hratio hratioSmall
  rw [hcenter, gradientRescale_excess_integral function center hscale _ ratio,
    gradientRescale_excess_integral function center hscale reference 2] at hosc
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr (pow_pos hscale 3))).mp
  calc
    _ ≤ constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) *
        ((scale ^ 3)⁻¹ * (∫ point in closedBall center (scale * 2),
          gradientExcessSquare function reference point)) := hosc
    _ = _ := by ring

end JSPPenrose.CompactFlatHessian
