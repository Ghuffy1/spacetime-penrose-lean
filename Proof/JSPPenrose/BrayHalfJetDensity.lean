import JSPPenrose.BrayHalfChristoffelJet

/-! Quantitative inverse and volume estimates in a fixed neighborhood of the identity. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t h ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}

variable {D : CovariantTensor}

theorem norm_tensor_one : ‖(1 : CovariantTensor)‖ = 1 := by
  change ‖Matrix.diagonal (fun _ : SpatialIndex => (1:ℝ))‖ = 1
  rw [Matrix.norm_diagonal]
  simp

theorem inverse_bounds (hd : D.det ≠ 0) (hs : ‖D-1‖ ≤ ε) (he : ε ≤ 1/100) :
    ‖D⁻¹‖ ≤ 2 ∧ ‖D⁻¹-1‖ ≤ 6*ε := by
  have hi := norm_inverse_sub_one_le D hd
  have h1 := norm_le_norm_sub_add D⁻¹ 1
  rw [norm_tensor_one] at h1
  have h2 : ‖D⁻¹‖ ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (hs.trans he) (norm_nonneg D⁻¹)]
  exact ⟨h2,by nlinarith [mul_le_mul h2 hs (norm_nonneg _) (by norm_num)]⟩

theorem triple_bound {a b c a' b' c' : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (hb' : |b'| ≤ 1) (hc' : |c'| ≤ 1) (h₁ : |a-a'| ≤ ε) (h₂ : |b-b'| ≤ ε)
    (h₃ : |c-c'| ≤ ε) : |a*b*c-a'*b'*c'| ≤ 7*ε := by
  have he : 0 ≤ ε := (abs_nonneg _).trans h₁
  rw [show a*b*c-a'*b'*c' = a*b*(c-c')+a*(b-b')*c'+(a-a')*b'*c' by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ 2*2*ε+2*ε*1+ε*1*1 := by gcongr
    _ = _ := by ring

theorem determinant_bound (hs : ‖D-1‖ ≤ ε) (he : ε ≤ 1/100) : |D.det-1| ≤ 42*ε := by
  let I : CovariantTensor := 1
  have h₁ : ‖I‖ = 1 := norm_tensor_one
  have h₂ : ‖D‖ ≤ 2 := by
    have h := norm_le_norm_sub_add D I
    unfold I at *
    linarith
  have ha (i j : SpatialIndex) : |D i j| ≤ 2 :=
    (Matrix.norm_apply_le_norm _).trans h₂
  have hb (i j : SpatialIndex) : |I i j| ≤ 1 :=
    (Matrix.norm_apply_le_norm _).trans h₁.le
  have hc (i j : SpatialIndex) : |D i j - I i j| ≤ ε :=
    (Matrix.norm_apply_le_norm (D-I)).trans hs
  have ht (i j k : SpatialIndex) := abs_le.mp
    (triple_bound (ha 0 i) (ha 1 j) (hb 1 j) (hb 2 k) (hc 0 i) (hc 1 j) (hc 2 k))
  have hI : I.det = 1 := Matrix.det_one
  rw [← hI, Matrix.det_fin_three, Matrix.det_fin_three]
  have t₁ := ht 0 1 2
  have t₂ := ht 0 2 1
  have t₃ := ht 1 0 2
  have t₄ := ht 1 2 0
  have t₅ := ht 2 0 1
  have t₆ := ht 2 1 0
  apply abs_le.mpr
  constructor <;> linarith only [t₁,t₂,t₃,t₄,t₅,t₆]

theorem density_bounds (hs : ‖D-1‖ ≤ ε) (he : ε ≤ 1/100) :
    0 < D.det ∧ 1/2 ≤ Real.sqrt D.det ∧ Real.sqrt D.det ≤ 2 ∧
      |Real.sqrt D.det - 1| ≤ 42*ε := by
  obtain ⟨hl,hu⟩ := abs_le.mp (determinant_bound hs he)
  have hd : 0 < D.det := by linarith
  have hs' := Real.sq_sqrt hd.le
  have hp := Real.sqrt_nonneg D.det
  have hr : 0 ≤ ε := (norm_nonneg _).trans hs
  refine ⟨hd,?_,?_,abs_le.mpr ⟨?_,?_⟩⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

end JSPPenrose.BrayHalf.Shell
