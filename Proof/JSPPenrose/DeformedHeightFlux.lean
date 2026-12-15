import JSPPenrose.DeformedFluxCalculus
import JSPPenrose.GraphDeterminant
import JSPPenrose.CoupledLapseProfile

/-! Coordinate divergence of the graph gradient term in the conformal curvature identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def factor (t : SpatialPoint → ℝ) (x : SpatialPoint) := Real.exp (2 * t x)

def heightFlux (A : TensorField) (l t : SpatialPoint → ℝ) (x : SpatialPoint) :=
  (factor t x * l x) • vectorFlux A (coordinateGradient A t) x

variable {g : TensorField} {t l f : SpatialPoint → ℝ} {x : SpatialPoint}

theorem factor_diff (ht : ContDiffAt ℝ 1 t x) : DifferentiableAt ℝ (factor t) x :=
  ((ht.differentiableAt one_ne_zero).const_mul (2:ℝ)).exp

theorem factor_partial (ht : ContDiffAt ℝ 1 t x) (i : SpatialIndex) :
    partialDerivative i (factor t) x = factor t x * (2 * partialDerivative i t x) := by
  have h := ((ht.differentiableAt one_ne_zero).hasFDerivAt.const_mul (2:ℝ)).exp
  unfold partialDerivative factor
  rw [h.fderiv]
  rfl

theorem lapse_partial (ht : ContDiffAt ℝ 1 t x) (n : ℝ) (i : SpatialIndex) :
    partialDerivative i (profileLapse n ∘ t) x =
      profileLapse n (t x) * profileSlope n (t x) * partialDerivative i t x := by
  have h := (profileLapse_hasDerivAt n (t x)).comp_hasFDerivAt x
    (ht.differentiableAt one_ne_zero).hasFDerivAt
  unfold partialDerivative
  rw [h.fderiv]
  rfl

theorem height_flux_diff (hd : ContDiffAt ℝ 1 g x) (hg : (g x).PosDef)
    (ht : ContDiffAt ℝ 2 t x) (hl : ContDiffAt ℝ 1 l x) :
    D1 (heightFlux g l t) x := by
  have hc := contDiffAt_coordinateGradient_order 1 hd ht hg.det_pos.ne'
  have h : D1 (coordinateGradient g t) x := fun i =>
    (contDiffAt_pi.mp hc i).differentiableAt (by norm_num)
  exact (h.flux hd hg).smul ((factor_diff (ht.of_le (by norm_num))).mul
    (hl.differentiableAt one_ne_zero))

theorem div_height_flux (hd : ContDiffAt ℝ 1 g x) (hg : (g x).PosDef)
    (hs : ∀ i j, (fun y => g y i j) = (fun y => g y j i))
    (ht : ContDiffAt ℝ 2 t x) (hl : ContDiffAt ℝ 1 l x) (p : ℝ)
    (hp : ∀ i, partialDerivative i l x = l x * p * partialDerivative i t x) :
    div (heightFlux g l t) x = density g x * (factor t x * l x) *
      (coordinateLaplacian g t x + (p+2) * gradientPairing g t t x) := by
  have hc := contDiffAt_coordinateGradient_order 1 hd ht hg.det_pos.ne'
  have h : D1 (coordinateGradient g t) x := fun i =>
    (contDiffAt_pi.mp hc i).differentiableAt (by norm_num)
  have ht' : ContDiffAt ℝ 1 t x := ht.of_le (by norm_num)
  have hf := factor_diff ht'
  have hl' := hl.differentiableAt one_ne_zero
  have hq : (∑ i, partialDerivative i (fun y => factor t y * l y) x *
      vectorFlux g (coordinateGradient g t) x i) =
      density g x * (factor t x * l x) * (p+2) * gradientPairing g t t x := by
    unfold gradientPairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [partialDerivative_mul hf hl',factor_partial ht',hp]
    simp only [vectorFlux,Pi.smul_apply,smul_eq_mul]
    ring
  unfold heightFlux
  rw [div_smul (u := fun y => factor t y * l y) (hf.mul hl') (h.flux hd hg),hq,
    div_gradient hd hg hs ht]
  ring

end JSPPenrose.Deformation
