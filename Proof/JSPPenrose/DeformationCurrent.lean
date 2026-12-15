import JSPPenrose.DeformationPatch

/-! Divergence of a symmetric tensor applied to the graph shift, including the exponential weight. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {g T K : TensorField} {l f t F : SpatialPoint → ℝ} {x : SpatialPoint}

theorem pull_gradient {G : CovariantTensor} (hg : G.PosDef) (p q : CartesianPoint) :
    p ⬝ᵥ (G⁻¹ *ᵥ q) = (G⁻¹ *ᵥ p) ⬝ᵥ q := by
  have h : p ᵥ* G⁻¹ = G⁻¹ *ᵥ p := by
    rw [← hg.inv.isHermitian.isSymm.eq, Matrix.vecMul_transpose,hg.inv.isHermitian.isSymm.eq]
  rw [Matrix.dotProduct_mulVec,h]

theorem mixed_eq (g T : TensorField) (s : SpatialPoint → CartesianPoint) (t : SpatialPoint → ℝ)
    {x : SpatialPoint} (hs : (T x).IsSymm) :
    mixed g T s t x = coordinateGradient g t x ⬝ᵥ (T x *ᵥ s x) := by
  unfold mixed
  rw [Finset.sum_comm]
  unfold dotProduct Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs.apply j i]
  ring

theorem Patch.weight_term (a : Patch g l f t x) (hs : (T x).IsSymm) :
    ∑ i, partialDerivative i (factor t) x *
      ((g x)⁻¹ *ᵥ tensorVectorCovector T (shiftVector g l f) x) i =
      2 * factor t x * lapseWeight g l f x * mixed g T (slope g l f) t x := by
  let q := T x *ᵥ slope g l f x
  have eq : tensorVectorCovector T (shiftVector g l f) x = lapseWeight g l f x • q := by
    change T x *ᵥ shiftVector g l f x = _
    rw [a.shift,Matrix.mulVec_smul]
  rw [eq,Matrix.mulVec_smul,mixed_eq _ _ _ _ hs,gradient_as_vector,
    ← pull_gradient a.positive]
  change _ = 2 * factor t x * lapseWeight g l f x * (differential t x ⬝ᵥ ((g x)⁻¹ *ᵥ q))
  rw [dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [factor_partial a.t₁]
  simp only [differential,Pi.smul_apply,smul_eq_mul]
  ring

theorem Patch.current_term (a : Patch g l f t x) (hd : ContDiffAt ℝ 1 T x) (hs : (T x).IsSymm) :
    covectorDivergence g (tensorVectorCovector T (shiftVector g l f)) x =
      lapseWeight g l f x * (action g T (slope g l f) x -
        pairing (g x) (T x) (auxiliaryTensor g l f x)) := by
  rw [covectorDivergence_tensor_shift g T l f a.g₁ a.positive a.symm hd hs a.l₁ a.f₂,
    a.shift,mul_sub]
  congr 1
  unfold action
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem Patch.current_div (a : Patch g l f t x) (hd : ContDiffAt ℝ 1 T x) (hs : (T x).IsSymm) :
    div (current g T l f t) x = charge g l f t x *
      (action g T (slope g l f) x - pairing (g x) (T x) (auxiliaryTensor g l f x) +
        2 * mixed g T (slope g l f) t x) := by
  unfold current
  rw [div_covector_scalar a.pos a.symm a.g₁ (a.contracted hd) (factor_diff a.t₁),
    a.weight_term hs,a.current_term hd hs]
  unfold charge
  ring

end JSPPenrose.Deformation
