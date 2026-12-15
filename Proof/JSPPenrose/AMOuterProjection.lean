import JSPPenrose.AMOuterTrace

/-! Symmetrising products of a vector and a bilinear form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

def Sym₃ (T : V₃) : Prop := (∀ i, Sym (T i)) ∧ (∀ i j, T i j = T j i)

def symProd (y : V₁) (A : V₂) : V₃ :=
  fun i => (1 / 3 : ℝ) • (y i • A + ot y (A i) + ot (A i) y)

def contract (T : V₃) (A : V₂) : V₁ := fun i => d₂ (T i) A

theorem Sym.prod {A : V₂} (ha : Sym A) (y : V₁) : Sym₃ (symProd y A) := by
  constructor
  · intro i j k
    simp only [symProd,ot,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    rw [ha j k]; ring
  · intro i j
    ext k
    simp only [symProd,ot,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    rw [ha i j]; ring

theorem d₃_symProd {T : V₃} (ht : Sym₃ T) (y : V₁) (A : V₂) :
    d₃ T (symProd y A) = d₁ y (contract T A) := by
  have he (i : I) : d₂ (T i) (ot (A i) y) = d₂ (T i) (ot y (A i)) := by
    rw [d₂_ot,d₂_ot,(ht.1 i).mv,d₁_comm]
  have h : ∑ i, d₂ (T i) (ot y (A i)) = ∑ i, y i * d₂ (T i) A := by
    simp only [d₂,ot,d₁_smul_right,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ht.2 i j]
  unfold d₃
  simp only [symProd,d₂_smul_right,d₂_add_right,he,← Finset.mul_sum,Finset.sum_add_distrib,h]
  change _ = ∑ i, y i * d₂ (T i) A
  ring

theorem symProd_pair {A B : V₂} (ha : Sym A) (hb : Sym B) (y z : V₁) :
    d₃ (symProd y A) (symProd z B) =
      (d₁ y z * d₂ A B + 2 * d₁ (mv A z) (mv B y)) / 3 := by
  rw [d₃_symProd (ha.prod _)]
  have h (i : I) : d₂ (ot y (A i)) B = d₁ (A i) (mv B y) := by
    rw [d₂_comm,d₂_ot,hb.mv,d₁_comm]
  have h' (i : I) : d₂ (ot (A i) y) B = d₁ (A i) (mv B y) := by rw [d₂_comm,d₂_ot]
  have hc : contract (symProd y A) B =
      (1 / 3 : ℝ) • (d₂ A B • y + mv A (mv B y) + mv A (mv B y)) := by
    ext i
    simp only [contract,symProd,d₂_smul_left,d₂_add_left,h,h',Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    change _ = 1 / 3 * (d₂ A B * y i + d₁ (A i) (mv B y) + d₁ (A i) (mv B y))
    ring
  rw [hc,d₁_smul_right,d₁_add_right,d₁_add_right,d₁_smul_right,ha.mv z (mv B y),d₁_comm z y]
  ring

end JSPPenrose.AMOuter.Curvature
