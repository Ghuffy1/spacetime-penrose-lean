import JSPPenrose.GapPullArc

/-! Polarization of the second derivatives along the contact arcs. -/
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


open Elliptic CoupledWarp AsymptoticEnd ContinuousLinearMap
variable {B : CovariantTensor} {d : ℝ} {f : SpatialPoint → ℝ}


theorem pull_bilinear (x n z p : SpatialPoint) (B : CovariantTensor) (d : ℝ)
    (hf : ContDiffAt ℝ 2 f y) :
    let u := f ∘ comparisonMap x y n B d
    secondForm u x z p = secondForm f y (act B z) (act B p) -
        2 * d * fderiv ℝ f y n * ⟪z,p⟫ := by
  intro u
  have he (z : SpatialPoint) : secondForm u x z z = secondForm f y (act B z) (act B z) -
      2 * d * fderiv ℝ f y n * ‖z‖^2 := (pull_arc x n z B d hf).2
  have hy : secondForm f y (act B p) (act B z) = secondForm f y (act B z) (act B p) :=
    hf.isSymmSndFDerivAt (by norm_num) _ _
  have hx : secondForm u x p z = secondForm u x z p :=
    (comparisonMap_comp x n B d hf).isSymmSndFDerivAt (by norm_num) _ _
  have ha := he (z+p)
  simp only [map_add,add_apply,norm_add_sq_real,hy,hx] at ha
  linarith only [ha,he z,he p]

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
