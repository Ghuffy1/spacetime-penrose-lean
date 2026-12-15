import JSPPenrose.AMOuterKato

/-! Positivity in the blow-up limit of the angle-weighted Bochner and Simons identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

/-- Hessian terms after removing the drift produced by differentiating the weight. -/
def hes (B : V₂) (y v : V₁) (b : ℝ) : ℝ :=
  d₂ B B + tilt b * d₁ (mv B v) (mv B v)
    - 2 * b * (d₁ y (mv B y) + tilt b * d₁ y v * d₁ y (mv B v))

theorem hes_bound (B : V₂) (y v : V₁) {b s : ℝ}
    (hb : b = 1 ∨ d₁ v v = 1) (ht : tr B = -(s + d₁ y y)) :
    traceCoeff b * (s + (1 + b) * d₁ y y) ^ 2 -
      b^2 * d₁ y y * (d₁ y y + tilt b * d₁ y v ^ 2) ≤ hes B y v b := by
  let C := B - b • ot y y
  have he : traceCoeff b * tr C ^ 2 ≤ d₂ C C + tilt b * d₁ (mv C v) (mv C v) := by
    rcases hb with rfl|h
    · unfold traceCoeff tilt
      linarith only [d₂_trace C]
    · exact weighted_trace C h (tilt_nonneg b)
  have ht' : tr C = -(s + (1 + b) * d₁ y y) := by
    have ht₀ : d₂ (ot y y) eye = d₁ y y := tr_ot _ _
    unfold C tr
    rw [d₂_sub_left,d₂_smul_left,ht₀,show d₂ B eye = _ from ht]; ring
  rw [ht',neg_sq] at he
  simp only [C,mv_sub,mv_smul,mv_ot,d₂_sub_left,d₂_sub_right,d₂_smul_left,d₂_smul_right,
    d₁_sub_left,d₁_sub_right,d₁_smul_left,d₁_smul_right,d₂_comm (ot y y) B,
    d₂_ot B,ot_ot,d₁_comm (mv B v) y] at he
  unfold hes
  linarith only [he]

def bochner (A B : V₂) (y v : V₁) (T : V₃) (b : ℝ) : ℝ :=
  hes B y v b - d₁ (mv A y) (mv A y) +
    3 / 7 * d₃ T T - 2 * (1 - 3 / 7 * (1 - b)) * d₁ y (contract T A) -
    3 / 7 * d₂ A A ^ 2 +
    b / 2 * (d₂ A A - (1 - b) * d₁ y y) *
      (d₁ y y + tilt b * d₁ y v ^ 2 + 3 / 7 * d₂ A A)

theorem bochner_positive {A B : V₂} {y v : V₁} {T : V₃} {b : ℝ}
    (ha : Sym A) (htr : tr A = 0) (ht : Sym₃ T) (h0 : ∀ i, tr (T i) = 0)
    (he : tr B = -(d₂ A A + d₁ y y)) (hb : 0 ≤ b) (hu : b ≤ 1)
    (hw : b = 1 ∨ (d₁ v v = 1 ∧ mv A v = 0)) :
    (d₂ A A + d₁ y y)^2 / 1000 ≤ bochner A B y v T b := by
  have hC := hes_bound B y v (hw.imp id And.left) he
  have hK := kato ht h0 ha htr y (1 - 3 / 7 * (1 - b))
  unfold bochner
  rcases hw with rfl|⟨hv,hvA⟩
  · have h := general_positive (d₂ A A) (d₁ y y)
    have hz : tilt 1 = 0 := by norm_num [tilt]
    rw [hz] at h hC ⊢
    linarith only [hC,hK,h,ricci ha htr y]
  · have h := cylinder_positive (d₂_nonneg A) (d₁_nonneg y) hb hu
    have hx : d₁ y v ^ 2 ≤ d₁ y y := by simpa [hv] using d₁_cs y v
    have h1 := mul_le_mul_of_nonneg_left hx
      (show 0 ≤ b * (1 + b) / 2 * tilt b * d₁ y y from
        by have := tilt_nonneg b; have := d₁_nonneg y; positivity)
    have h2 : 0 ≤ b * tilt b * d₂ A A * d₁ y v ^ 2 :=
      by have := tilt_nonneg b; have := d₂_nonneg A; positivity
    linarith only [hC,hK,h,h1,h2,ricci_cylinder ha htr hv hvA y]

end JSPPenrose.AMOuter.Curvature
