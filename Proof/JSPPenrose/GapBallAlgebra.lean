import JSPPenrose.GapWeight

/-! Fourth-power lower support and the quadratic cost of changing the slope of a small ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


theorem fourth_affine (h e : ℝ) :
    h^4 + 4*h^3*e ≤ (h+e)^4 := by
  rw [← sub_nonneg, show (h+e)^4 - (h^4 + 4*h^3*e) =
    e^2*((e+2*h)^2+2*h^2) by ring]
  positivity

theorem ball_sq_bound {h m l D K b : ℝ} (hh : h ≤ R^2) (hb : 0 ≤ b)
    (hD : (K+1)^2+2*R^2+1 ≤ D) (hm : m ≤ ((K+1)*h)^2*b) :
    (h^2)^2 + 2 * (h^2 * (h * (-4*l) - D*b)) + m ≤ ((h - 2*l - b)^2)^2 := by
  have he : 0 ≤ (2*D-4*h-(K+1)^2) := by linarith [sq_nonneg (K+1)]
  calc
    _ ≤ h^4 + 4*h^3*(-2*l-b) := by
      linarith only [hm, mul_nonneg (mul_nonneg he (sq_nonneg h)) hb]
    _ ≤ (h+(-2*l-b))^4 := fourth_affine _ _
    _ = _ := by ring

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
