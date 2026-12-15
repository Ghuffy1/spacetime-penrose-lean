import JSPPenrose.AMOuterSlope

/-! Simons' identity in graph frames with lower-order perturbations tending to zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def shape (h : Seq) : Coefficients :=
  fun i j n z => ∑ k, tangent h i k n z * sf h k j n z

def curvatureSq (h : Seq) : Seq :=
  fun n z => damping h n z * (∑ i, ∑ j, shape h i j n z * shape h j i n z)

variable {R : Coefficients} {h : Seq} {A : V₂} {T : V₃}

theorem eye_mul {α : Type*} [AddCommMonoid α] [Module ℝ α] (v : I → α) (i : I) :
    ∑ j, eye i j • v j = v i := by simp [eye,ite_smul]

theorem eye_dot (v : V₁) (i : I) : ∑ j, eye i j * v j = v i := by
  exact eye_mul v i

theorem cubic_alt (ha : Sym A) (i j : I) :
    ∑ k, sqMat A i k * A k j = cubic A i j := by
  have h : sqMat A i = mv A (A i) := by ext k; exact d₁_comm _ _
  rw [cubic,ha.mv,h.symm]
  unfold d₁
  exact Finset.sum_congr rfl fun k _ => by rw [ha k j]

theorem Frame.shape (F : Frame R h A T) (i j : I) :
    JL (center R) (Curvature.shape h i j) (A i j) (T i j) 0 := by
  have hk := JL.sum fun k => (F.tangentLap i k).mul (F.cubic k j) F.coeff
  refine hk.rewrite (eye_dot (fun k => A k j) i) ?_ ?_
  · simp only [smul_zero,zero_add]
    exact eye_mul (fun k => T k j) i
  · simp only [d₁,Pi.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero,add_zero,
      Finset.sum_add_distrib]
    rw [eye_dot (fun k => 2 * Curvature.cubic A k j) i]
    simp_rw [mul_comm (A _ j) (-2 * _),mul_assoc (-2 : ℝ)]
    rw [← Finset.mul_sum,cubic_alt F.sym]
    ring

theorem sum_contraction (ht : Sym₃ T) (A : V₂) :
    (∑ i, ∑ j, (A i j • T i j + A i j • T i j)) = (2 : ℝ) • contract T A := by
  ext k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,contract,
    d₂,d₁,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht.2 k i,ht.1 i k j]
  ring

theorem Frame.curvature (F : Frame R h A T) :
    JL (center R) (curvatureSq h) (d₂ A A) ((2 : ℝ) • contract T A)
      (2 * d₃ T T - 2 * d₂ A A ^ 2) := by
  have hs (i j : I) := (F.shape i j).mul (F.shape j i) F.coeff
  have he (i j : I) :
      JL (center R) (fun n z => Curvature.shape h i j n z * Curvature.shape h j i n z)
        (A i j * A i j) (A i j • T i j + A i j • T i j) (2 * d₁ (T i j) (T i j)) := by
    have hk := hs i j
    rw [F.sym j i,F.sym₃.2 j i,mul_zero,zero_add,zero_add] at hk
    exact hk
  have hz := JL.sum fun i => JL.sum fun j => he i j
  have hl : (∑ i, ∑ j, 2 * d₁ (T i j) (T i j)) = 2 * d₃ T T := by
    simp only [d₃,d₂,Finset.mul_sum]
  rw [sum_contraction F.sym₃,hl] at hz
  change JL (center R) _ (d₂ A A) _ _ at hz
  refine (F.dampingLap.mul hz F.coeff).rewrite (by simp) (by simp) ?_
  simp [d₁]; ring

end JSPPenrose.AMOuter.Curvature
