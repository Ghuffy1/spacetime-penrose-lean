import JSPPenrose.AMOuterVertical

/-! The limiting differential inequality for a weighted graph curvature test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def test (h d : Seq) (v : ℕ → V₁) (t u : Seq) : Seq := fun n p =>
  u n p * (gradSq h (logAngle h d) n p + tilted t h d v n p + 3/7 * curvatureSq h n p)

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}

theorem d₁_zero (x : V₁) : d₁ 0 x = 0 := by simp [d₁]

theorem Gauge.test (G : Gauge R h d v a A T y B w l) {t u : Seq} {b : ℝ}
    (ht : JL (center R) t (tilt b) 0 0) (hc : b = 1 ∨ l = 0)
    (hu : JL (center R) u 1 ((-b) • y) (b * (d₂ A A + d₁ y y) + b^2 * d₁ y y)) :
    ∃ p x k, JL (center R) (Curvature.test h d v t u) p x k ∧
      k / 2 + d₁ y x = bochner A B y w T b := by
  have hs := (JL.fixed (3/7)).mul G.curvature G.coeff
  have hq := (G.gradSq.add (G.tilted ht hc)).add hs
  refine ⟨_,_,_,hu.mul hq G.coeff,?_⟩
  simp only [d₁_add_right,d₁_smul_left,d₁_smul_right,d₁_zero,d₁_comm y 0]
  unfold bochner hes
  ring

theorem zero_of_sq {x : V₁} (h : d₁ x x = 0) : x = 0 := by
  ext i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp h i
    (Finset.mem_univ _)
  exact mul_self_eq_zero.mp he

theorem bochner_strict {b : ℝ} (ha : Sym A) (htr : tr A = 0)
    (ht : Sym₃ T) (h0 : ∀ i, tr (T i) = 0) (he : tr B = -(d₂ A A + d₁ y y))
    (hb : 0 ≤ b) (hu : b ≤ 1) (hw : b = 1 ∨ (d₁ w w = 1 ∧ mv A w = 0))
    (hn : 0 < d₂ A A + d₁ y y + d₂ B B + d₃ T T) :
    0 < bochner A B y w T b := by
  have hs := d₂_nonneg A
  have hq := d₁_nonneg y
  rcases (add_nonneg hs hq).eq_or_lt with hz|hz
  · have hy : y = 0 := zero_of_sq (by linarith)
    have hs' : d₂ A A = 0 := by linarith
    subst y
    have hm : mv A 0 = 0 := by ext; simp [mv,d₁]
    simp only [bochner,hes,d₁_zero,hm,hs',zero_mul,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),
      zero_add,add_zero] at hn ⊢
    linarith only [hn,d₂_nonneg B,d₃_nonneg T,mul_nonneg (tilt_nonneg b) (d₁_nonneg (mv B w))]
  · exact lt_of_lt_of_le (by positivity)
      (bochner_positive ha htr ht h0 he hb hu hw)

theorem Gauge.strict (G : Gauge R h d v a A T y B w l) {b : ℝ}
    (hb : 0 ≤ b) (hu : b ≤ 1) (hc : b = 1 ∨ l = 0)
    (hn : 0 < d₂ A A + d₁ y y + d₂ B B + d₃ T T) :
    0 < bochner A B y w T b := by
  refine bochner_strict G.sym G.trace G.sym₃ G.trace₃ G.jacobi_trace hb hu ?_ hn
  rcases hc with h1|h0
  · exact Or.inl h1
  · exact Or.inr ⟨by simpa [h0] using G.unit,G.vertical h0⟩

end JSPPenrose.AMOuter.Curvature
