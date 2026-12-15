import JSPPenrose.ExteriorRadialTrace

/-! Radial traces of the ambient inverse and its rank-one correction, including the connection term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

abbrev ConnectionArray := SpatialIndex → SpatialIndex → SpatialIndex → ℝ

def radialForm (d : ℝ) (A : CovariantTensor) (v : SpatialPoint) (B : ConnectionArray) :=
  radialTrace d A v + ∑ k, (∑ i, ∑ j, A i j * B k i j) * v k

def axis (g : CovariantTensor) (v : SpatialPoint) := vecMulVec (g *ᵥ v.ofLp) (g *ᵥ v.ofLp)

def scaledΓ (g : TensorField) (x : SpatialPoint) : ConnectionArray :=
  fun k i j => ‖x‖ * gamma g x k i j

theorem radialForm_flat (d : ℝ) {v : SpatialPoint} (hv : ‖v‖ = 1) :
    radialForm d 1 v 0 = d-1 ∧ radialForm d (axis 1 v) v 0 = d+1 := by
  have hs : ∑ i, (v i)^2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    simpa only [hv,one_pow,Real.norm_eq_abs,sq_abs] using h.symm
  simp only [radialForm,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,
    add_zero,radialTrace_flat d hv,true_and,axis,one_mulVec]
  have hp (i j : SpatialIndex) :
      v i * v j * ((d+2)*v i*v j - (1:CovariantTensor) i j) =
      (d+2)*((v i)^2*(v j)^2) - (if i=j then (v i)^2 else 0) := by
    rw [Matrix.one_apply]
    split
    · subst j; ring
    · ring
  simp only [radialTrace,vecMulVec_apply,hp,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,hs,mul_one]
  ring

theorem radialForm_lin (d a : ℝ) (A T : CovariantTensor) (v : SpatialPoint) (B : ConnectionArray) :
    radialForm d (A-a • T) v B = radialForm d A v B - a * radialForm d T v B := by
  simp only [radialForm,radialTrace,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  ring

theorem axis_continuous : Continuous (fun p : CovariantTensor × SpatialPoint => axis p.1 p.2) := by
  unfold axis
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [vecMulVec_apply,mulVec,dotProduct]
  fun_prop

theorem radialForm_continuous (d : ℝ) :
    Continuous (fun p : CovariantTensor × SpatialPoint × ConnectionArray =>
      radialForm d p.1 p.2.1 p.2.2) := by
  unfold radialForm radialTrace
  fun_prop

end JSPPenrose.FixedProfileJet.Exterior
