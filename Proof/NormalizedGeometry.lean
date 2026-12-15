module
public import ScaledAffine
import all ProofAffine.GradientAffine
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.ScaledSlope
open MeasureTheory Filter Set Metric NormedSpace Manifold SmoothCoordinateChart FixedProfileJet
open GradientDrop GradientPhase GradientAffine CompactFlatHessian EllipticPdes.Embedding
open EllipticPdes.Sobolev
open scoped Manifold Topology ContDiff ENNReal Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def slopeNormalize (f : SpatialPoint → ℝ) (center : SpatialPoint) (r m : ℝ) :
    SpatialPoint → ℝ := m⁻¹ • gradientRescale f center r

theorem slopeNormalize_norm_fderiv (f : SpatialPoint → ℝ) (center : SpatialPoint) {r m : ℝ}
    (hr : 0<r) (hm : 0<m) (x : SpatialPoint) :
    ‖fderiv ℝ (slopeNormalize f center r m) x‖=m⁻¹*‖gradient f (positiveAffineEquiv center hr x)‖ := by
  rw [slopeNormalize,fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm),
    ←toDual_gradient,LinearIsometryEquiv.norm_map,gradientRescale_gradient _ _ hr]
  rfl

theorem slopeNormalize_hessianSquare (f : SpatialPoint → ℝ) (center : SpatialPoint) {r m : ℝ}
    (hr : 0<r) (hm : 0<m) (x : SpatialPoint) (hf : ContDiffAt ℝ 2 f (positiveAffineEquiv center hr x)) :
    hessianSquare (slopeNormalize f center r m) x = (r^2/m^2)*hessianSquare f (positiveAffineEquiv center hr x) := by
  have he : slopeNormalize f center r m = (r/m) • hessianRescale f center r := by
    funext y
    simp only [slopeNormalize,gradientRescale,hessianRescale,Pi.smul_apply,smul_eq_mul]
    field_simp
  have hp (i : SpatialIndex) (a : ℝ) (g : SpatialPoint → ℝ) : partialD i (a • g) = a • partialD i g := by
    funext y; simp only [partialD,fderiv_const_smul_field,Pi.smul_apply,ContinuousLinearMap.smul_apply]
  rw [he]
  simp only [hessianSquare,hp,Pi.smul_apply,smul_eq_mul,hessianRescale_second_partial f center hr x hf,
    mul_pow,div_pow,Finset.mul_sum,positiveAffineEquiv_apply]

theorem normalized_slope_relative (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (f : SpatialPoint → ℝ) (center : SpatialPoint) {r m : ℝ} (hr : 0<r) (hm : 0<m) (x : SpatialPoint)
    (hmetric : ‖Elliptic.matrixCLM (c.metricInCoordinates data (positiveAffineEquiv center hr x))⁻¹-1‖ ≤ 1/16) :
    let z := ‖fderiv ℝ (slopeNormalize f center r m) x‖
    |(m^2)⁻¹*c.profileSlopeSquareInChart data f (positiveAffineEquiv center hr x)-z^2|≤(1/16)*z^2 := by
  dsimp only
  rw [slopeNormalize_norm_fderiv _ _ hr hm,mul_pow,inv_pow,←mul_sub,abs_mul,abs_of_pos (by positivity : 0<(m^2)⁻¹)]
  rw [mul_left_comm (1/16:ℝ)]
  exact mul_le_mul_of_nonneg_left (slope_relative_error hmetric) (by positivity)

/-- The normalized Euclidean Hessian energy is dominated by the intrinsic energy
and a radius-squared connection error with a constant independent of the slope budget. -/
theorem normalized_flat_coercivity (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F : M → ℝ) (center : SpatialPoint) {r m α β G ν δ : ℝ} (hr : 0<r) (hm : 0<m)
    (hα : 0<α) (hβ : 0<β) (hG : 0≤G) (hδ : 0≤δ) (hbudget : β*(18*G^2)≤α*ν)
    (x : SpatialPoint) (hy : positiveAffineEquiv center hr x ∈ c.chart.target)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (c.chart.symm (positiveAffineEquiv center hr x))) :
    let y := positiveAffineEquiv center hr x
    let f := F ∘ c.chart.symm
    let g := c.metricInCoordinates data
    let q := c.profileSlopeSquareInChart data f
    let H := data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
    q y≤m^2 → ‖Elliptic.matrixCLM (g y)⁻¹-1‖≤1/16 → ν≤c.volumeDensity data y →
      (∀ i, g y i i≤G) → (∀ k i j, r*|coordinateChristoffel g y k i j|≤δ) →
      β*hessianSquare (slopeNormalize f center r m) x ≤ α*(r^2/m^2)*(c.volumeDensity data y*H)+β*108*δ^2 := by
  intro y f g q H hq hmetric hρ hdiag hΓ
  have hC : ContDiffAt ℝ 2 f y := c.scalar_contDiffAt_of_contMDiffAt_two F hy hf
  have hH : 0≤H := data.intrinsicTensorNormSq_nonneg _ _
  have hrel : |q y-‖gradient f y‖^2| ≤ (1/16)*‖gradient f y‖^2 := slope_relative_error hmetric
  have hgrad : ‖gradient f y‖^2≤2*m^2 := by nlinarith only [(abs_le.mp hrel).1,hq,sq_nonneg m]
  have he := c.hessianSquare_le_intrinsic_add_christoffel data F hy hf G (δ/r) hG
    (div_nonneg hδ hr.le) hdiag (fun k i j => (le_div_iff₀ hr).mpr (by simpa only [mul_comm r] using hΓ k i j))
  change hessianSquare f y ≤ 18*G^2*H+54*(δ/r)^2*‖gradient f y‖^2 at he
  rw [slopeNormalize_hessianSquare _ _ hr hm x hC]
  change β*(r^2/m^2*hessianSquare f y) ≤ _
  have hv := mul_le_mul_of_nonneg_left hρ hα.le
  have hp := mul_le_mul_of_nonneg_right (hbudget.trans hv) hH
  have hsum := mul_le_mul_of_nonneg_left he hβ.le
  have herr := mul_le_mul_of_nonneg_left hgrad (show 0≤β*(54*(δ/r)^2) by positivity)
  have hmid : β*hessianSquare f y ≤ α*(c.volumeDensity data y*H)+β*108*(δ/r)^2*m^2 := by
    nlinarith only [hp,hsum,herr]
  have h := mul_le_mul_of_nonneg_left hmid (show 0≤r^2/m^2 by positivity)
  calc
    _ = (r^2/m^2)*(β*hessianSquare f y) := by ring
    _ ≤ _ := h
    _ = _ := by field_simp

end JSPPenrose.ScaledSlope
#print axioms JSPPenrose.ScaledSlope.normalized_flat_coercivity
