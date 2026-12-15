import JSPPenrose.SupportSecondOrder

/-! Contraction of the Euclidean Hessian along a list of tangent directions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

def realize (v : CartesianPoint) : SpatialPoint := ∑ i, v i • spatialDirection i

theorem realize_pair (v : CartesianPoint) (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    fderiv ℝ f x (realize v) = v ⬝ᵥ grad f x := by
  simp only [realize,map_sum,map_smul,smul_eq_mul]
  rfl

theorem second_realize (v : CartesianPoint) (hf : ContDiffAt ℝ 2 f x) :
    secondForm f x (realize v) (realize v) =
      ∑ i, ∑ j, v i * v j * partialD i (partialD j f) x := by
  simp only [realize,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : partialD i (partialD j f) x = secondForm f x (spatialDirection i) (spatialDirection j) :=
    secondPartial_eq_fderiv_fderiv hf i j
  rw [he]
  ring

theorem contracted_realize {W m : CovariantTensor} (hf : ContDiffAt ℝ 2 f x)
    (he : ∀ i j, m i j = ∑ k, W k i * W k j) :
    (∑ i, ∑ j, m i j * partialD i (partialD j f) x) =
      ∑ k, secondForm f x (realize (W k)) (realize (W k)) := by
  simp only [he,Finset.sum_mul,second_realize _ hf]
  rw [Finset.sum_comm (f:=fun k i => ∑ j, W k i * W k j * partialD i (partialD j f) x)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end JSPPenrose.FixedProfileJet.Exterior
