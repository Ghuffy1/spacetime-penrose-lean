import JSPPenrose.TransitionFamily
import JSPPenrose.CoordinateLaplacian
import JSPPenrose.PositiveFamily

/-! Algebraic terms in the radial Laplacian and in the norm of the covector obtained by inserting its gradient into the tensor. -/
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


variable {B C t m R ε r : ℝ} {x : E}

def connectionOf (d : FirstData) (a i j : I) :=
  (∑ l, d.1⁻¹ a l * (d.2.2 i l j + d.2.2 j i l - d.2.2 l i j)) / 2

def radialWeight (d : FirstData) (n : E) := normForm d.1⁻¹ n

def radialDrift (d : FirstData) (n : E) (t : ℝ) :=
  ∑ i, ∑ j, d.1⁻¹ i j * (((1:CovariantTensor) i j - n i*n j)/t -
    ∑ a, connectionOf d a i j * n a)

def radialCovector (d : FirstData) (n : E) (i : I) :=
  ∑ a, (∑ j, d.1⁻¹ a j * n j) * d.2.1 a i

def radialCost (d : FirstData) (n : E) :=
  Real.sqrt (∑ i, ∑ j, d.1⁻¹ i j * radialCovector d n i * radialCovector d n j)

def formGradient (g k : TensorField) (u : E → ℝ) (z : E) (i : I) :=
  ∑ a, coordinateGradient g u z a * k z a i

def formCost (g k : TensorField) (u : E → ℝ) (z : E) :=
  Real.sqrt (∑ i, ∑ j, (g z)⁻¹ i j * formGradient g k u z i * formGradient g k u z j)

def coordinateSource (g k : TensorField) (u : E → ℝ) (z : E) :=
  coordinateLaplacian g u z + formCost g k u z

theorem connectionOf_scaled (R : ℝ) (g k : TensorField) (z : E) (a i j : I) :
    connectionOf (firstData R g k z) a i j = R * coordinateChristoffel g z a i j := by
  simp only [connectionOf,firstData,Matrix.of_apply,coordinateChristoffel,← mul_div_assoc,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem radialWeight_pos {d : FirstData} {n : E} (hd : d.1.PosDef) (hn : ‖n‖ = 1) :
    0 < radialWeight d n :=
  normForm_pos hd.inv (norm_pos_iff.mp (by rw [hn]; exact one_pos))

end JSPPenrose.RestCorrection
