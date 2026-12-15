import JSPPenrose.RegularizedHessianBound
import JSPPenrose.RescaledCoefficientBounds
import JSPPenrose.RescaledScalarEquation

/-! A uniform first and second derivative estimate for a bounded solution
of a homogeneous equation on a fixed Euclidean ball. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Diffuse.Capacity
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix.Norms.Elementwise
open CompactFlatHessian
variable {G A : TensorField} {L : SpatialPoint → SpatialPoint}
  {u : SpatialPoint → ℝ} {x z : SpatialPoint} {B R q r : ℝ}

structure InteriorControl (B : ℝ) (A : TensorField) (L : SpatialPoint → SpatialPoint)
    (x : SpatialPoint) : Prop where
  smooth : ContDiffAt ℝ ∞ A x
  drift : ContDiffAt ℝ 1 L x
  close : ‖Elliptic.matrixCLM (A x) - 1‖ ≤ 1 / 6
  opNorm : ‖Elliptic.matrixCLM (A x)‖ ≤ B
  derivative : ‖fderiv ℝ (fun y => Elliptic.matrixCLM (A y)) x‖ ≤ B
  transport : ‖L x‖ ≤ B
  variation : ‖fderiv ℝ L x‖ ≤ B
  symmetric : (Elliptic.matrixCLM (A x) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric

theorem interior_bound (hB : 1 ≤ B) :
    ∃ C > (0:ℝ), ∀ A L u, (∀ x ∈ closedBall (0 : SpatialPoint) 2, InteriorControl B A L x) →
      (∀ x ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ ∞ u x) →
      (∀ x ∈ closedBall (0 : SpatialPoint) 2, |u x| ≤ B) →
      (∀ x ∈ closedBall (0 : SpatialPoint) 2, Elliptic.nondivOperator
        (fun y => Elliptic.matrixCLM (A y)) L (fun _ => 0) u x = 0) →
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k u 0‖ ≤ C := by
  have hb := zero_le_one.trans hB
  obtain ⟨C₁,h₁,he₁⟩ := exists_uniform_regularized_first_derivative (1/2) B (by norm_num) hb
  obtain ⟨C₂,h₂,he₂⟩ := exists_uniform_regularized_second_derivative (1/2) B (by norm_num) hb
  refine ⟨B+C₁+C₂,by linarith only [hB,h₁,h₂],?_⟩
  intro A L u hA hs hu he
  have hc (x) (hx : x ∈ closedBall (0:SpatialPoint) 2) (v : SpatialPoint) :=
    (quadratic_bounds_of_norm_sub_one _ ((hA x hx).close.trans (by norm_num)) v).1
  have heq (x) (hx : x ∈ closedBall (0:SpatialPoint) 2) :
      Elliptic.nondivOperator (fun y => Elliptic.matrixCLM (A y)) L (fun _ => 0) u x =
        RegularizedNorm.weightedCoordinateSource A (fun _ => 0) (fun _ => 1) (fun _ => 0) u 1 x := by
    simp [he x hx,RegularizedNorm.weightedCoordinateSource]
  have h₀ : (0:SpatialPoint) ∈ closedBall (0:SpatialPoint) 2 := mem_closedBall_self (by norm_num)
  intro k hk
  interval_cases k
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    linarith only [h₁,h₂,hu 0 h₀]
  · rw [norm_iteratedFDeriv_one]
    refine le_trans ?_ (show C₁ ≤ B + C₁ + C₂ by linarith only [hb,h₂])
    exact (he₁ A L (fun _ => 0) (fun _ => 1) (fun _ => 0) u
      (fun x hx => (hA x hx).smooth.of_le (by simp)) (fun x hx => (hA x hx).drift)
      (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
      (fun _ _ => contDiffAt_const) hs (fun _ _ => one_ne_zero) hc
      (fun x hx => (hA x hx).close) (fun x hx => (hA x hx).opNorm)
      (fun x hx => (hA x hx).derivative) (fun x hx => (hA x hx).transport)
      (fun x hx => (hA x hx).variation) (fun _ _ => by simpa using hb)
      (fun _ _ => by simpa using hb) (fun _ _ => by simpa using hB)
      (fun _ _ => by simpa using hb) (fun _ _ => by simpa using hb)
      (fun _ _ => by simpa using hb) hu heq).1 0 (mem_closedBall_self (by norm_num))
  refine le_trans ?_ (show C₂ ≤ B + C₁ + C₂ by linarith only [hb,h₁])
  exact he₂ A L (fun _ => 0) (fun _ => 1) (fun _ => 0) u
    (fun x hx => (hA x hx).smooth) (fun x hx => (hA x hx).drift)
    (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
    (fun _ _ => contDiffAt_const) hs (fun _ _ => one_ne_zero) hc
    (fun x hx => (hA x hx).close) (fun x hx => (hA x hx).opNorm)
    (fun x hx => (hA x hx).derivative) (fun x hx => (hA x hx).transport)
    (fun x hx => (hA x hx).variation) (fun _ _ => by simpa using hb)
    (fun _ _ => by simpa using hb) (fun _ _ => by simpa using hB)
    (fun _ _ => by simpa using hb) (fun _ _ => by simpa using hb)
    (fun _ _ => by simpa using hb) hu (hA 0 h₀).symmetric heq

end JSPPenrose.BrayHalf.Diffuse.Capacity
