module

public import JSPPenrose.ConstantHarmonicOscillation
public import JSPPenrose.HessianRescaling

/-!
The fixed-ball constant-coefficient oscillation estimate is invariant
under quadratic scalar normalization and affine changes of coordinates.
This form keeps the small unit-ball volume explicit.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

theorem exists_uniform_scaled_harmonic_oscillation
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ)
      (constantSource : ℝ) (center : SpatialPoint) {scale : ℝ}, 0 < scale →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ point ∈ closedBall center (scale * 2), ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall center (scale * 2),
        principalValue (fun _ => matrix) function point = constantSource) →
      ∀ (reference : CovariantTensor) {ratio : ℝ}, 0 ≤ ratio → ratio < 1 / 2 →
      (∫ point in closedBall center (scale * ratio), hessianExcessSquare function
        (fun row column => partialD row (partialD column function) center) point) ≤
      constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) *
        (∫ point in closedBall center (scale * 2), hessianExcessSquare function reference point) := by
  obtain ⟨constant, hconstant, hoscillation⟩ :=
    exists_uniform_constant_harmonic_hessian_oscillation ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨constant, hconstant, ?_⟩
  intro matrix function constantSource center scale hscale hcoercive hoperator hentries hclose
    hsmooth hequation reference ratio hratio hratioSmall
  have hmap (radius : ℝ) (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) radius) :
      center + scale • point ∈ closedBall center (scale * radius) := by
    rw [← image_closedBall_affine_rescale center hscale radius]
    exact mem_image_of_mem _ hpoint
  have hscaledSmooth (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) (hessianRescale function center scale) point :=
    hessianRescale_contDiffAt function center scale point (hsmooth _ (hmap 2 point hpoint))
  have hscaledEquation (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      principalValue (fun _ => matrix) (hessianRescale function center scale) point = constantSource := by
    rw [hessianRescale_principal (fun _ => matrix) function center hscale point
      ((hsmooth _ (hmap 2 point hpoint)).of_le (by simp))]
    exact hequation _ (hmap 2 point hpoint)
  have hcenter : center ∈ closedBall center (scale * 2) :=
    mem_closedBall_self (by positivity)
  have hcenterHessian : (fun row column =>
      partialD row (partialD column (hessianRescale function center scale)) (0 : SpatialPoint)) =
      fun row column => partialD row (partialD column function) center := by
    funext row column
    have h := hessianRescale_second_partial function center hscale 0
      (by simpa only [smul_zero, add_zero] using (hsmooth center hcenter).of_le (by simp)) row column
    simpa only [smul_zero, add_zero] using h
  have hinnerSubset : closedBall center (scale * ratio) ⊆ closedBall center (scale * 2) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (by linarith) hscale.le)
  have hosc := hoscillation matrix (hessianRescale function center scale) constantSource
    hcoercive hoperator hentries hclose hscaledSmooth hscaledEquation reference hratio hratioSmall
  rw [hcenterHessian,
    hessianRescale_excess_integral function center hscale _ ratio
      (fun point hpoint => (hsmooth point (hinnerSubset hpoint)).of_le (by simp)),
    hessianRescale_excess_integral function center hscale reference 2
      (fun point hpoint => (hsmooth point hpoint).of_le (by simp))] at hosc
  have hpow : 0 < scale ^ 3 := pow_pos hscale _
  have hcancel : ∀ left right : ℝ,
      (scale ^ 3)⁻¹ * left ≤ (scale ^ 3)⁻¹ * right → left ≤ right :=
    fun _ _ h => (mul_le_mul_iff_right₀ (inv_pos.mpr hpow)).mp h
  apply hcancel
  calc
    _ ≤ constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) *
        ((scale ^ 3)⁻¹ * (∫ point in closedBall center (scale * 2),
          hessianExcessSquare function reference point)) := hosc
    _ = _ := by ring

end

end JSPPenrose.CompactFlatHessian
