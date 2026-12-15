import JSPPenrose.DilationTrace
import JSPPenrose.DilationCurvature
import JSPPenrose.ConstraintMarginOrder

/-! Physical rescaling of the momentum and energy constraint densities and of their dominant energy margin. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {G K : Field} {R : ℝ}

theorem zoom_divergence (hg : Regular G) (hk : Regular K) (R : ℝ) (i : I) (x : E) :
    tensorDivergence (toTensor (zoom R 1 G)) (toTensor (zoom R R K)) x i =
      R^2 * tensorDivergence (toTensor G) (toTensor K) (R • x) i := by
  rw [tensorDivergence,tensorDivergence,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [zoom_one,zoom_partial hk]
  simp only [zoom_gamma hg,zoom_value,Matrix.smul_apply,smul_eq_mul]
  have he : ∂ₑ a (fun y => toTensor K y j i) = ∂ₑ a (K j i) := rfl
  rw [he]
  simp only [Fin.sum_univ_three]
  ring

theorem zoom_momentum (hg : Regular G) (hk : Regular K) (hr : 0 < R) (i : I) (x : E) :
    momentumDensity (toTensor (zoom R 1 G)) (toTensor (zoom R R K)) x i =
      R^2 * momentumDensity (toTensor G) (toTensor K) (R • x) i := by
  rw [momentumDensity,momentumDensity,zoom_divergence hg hk,zoom_trace_partial _ _ hr,
    mul_sub]

theorem zoom_energy (hg : Regular G) (K : Field) (hr : 0 < R) (x : E) :
    energyDensity (toTensor (zoom R 1 G)) (toTensor (zoom R R K)) x =
      R^2 * energyDensity (toTensor G) (toTensor K) (R • x) := by
  rw [energyDensity,energyDensity,zoom_curvature hg hr,zoom_trace_value,zoom_norm_sq]
  ring

theorem zoom_momentum_sq (hg : Regular G) (hk : Regular K) (hr : 0 < R) (x : E) :
    momentumNormSq (toTensor (zoom R 1 G)) (toTensor (zoom R R K)) x =
      (R^2)^2 * momentumNormSq (toTensor G) (toTensor K) (R • x) := by
  simp only [momentumNormSq,zoom_momentum hg hk hr,zoom_one,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem zoom_margin (hg : Regular G) (hk : Regular K) (hr : 0 < R) (x : E) :
    margin (zoom R 1 G) (zoom R R K) x = R^2 * margin G K (R • x) := by
  rw [margin,margin,zoom_energy hg _ hr,zoom_momentum_sq hg hk hr,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _),mul_sub]

end JSPPenrose.RestCorrection
