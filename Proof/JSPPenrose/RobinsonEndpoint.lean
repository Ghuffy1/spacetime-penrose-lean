import JSPPenrose.RobinsonBands

/-! One-sided low-level control and two-sided high-level control in the tent identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

variable {δ a b c s k : ℝ}

variable {ε z : ℝ}

lemma bend_estimate (hd : 0 < δ) (hu : δ ≤ 1/10) (he : 0 < ε) (hs : s ∈ Ioo (0 : ℝ) 1)
    (h₀ : s ≤ 2*δ → z ≤ ε) (h₁ : 1-4*δ ≤ s → |z| ≤ ε) :
    (1-s) * bend δ s * z ≤ ε *
      (density δ δ s + 2*density (1-4*δ) δ s + density (1-2*δ) δ s) := by
  have ha : (1-s)*z*density δ δ s ≤ ε*density δ δ s := by
    by_cases h : density δ δ s = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_right _ (density_nonneg _ _ hd)
    have hx := h₀ (by linarith [(density_band hd h).2])
    exact (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs.2.le)).trans
      (mul_le_of_le_one_left he.le (by linarith [hs.1]))
  have hb : (1-s)*(1-3*δ)*(-z)*density (1-4*δ) δ s ≤
      4*δ*ε*density (1-4*δ) δ s := by
    by_cases h : density (1-4*δ) δ s = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_right _ (density_nonneg _ _ hd)
    have hbs := (density_band hd h).1
    have hx := neg_le_abs z |>.trans (h₁ hbs)
    have hn : 0 ≤ 1-3*δ := by linarith
    have hj : 0 ≤ 1-s := sub_nonneg.mpr hs.2.le
    apply (mul_le_mul_of_nonneg_left hx (mul_nonneg hj hn)).trans
    apply mul_le_mul_of_nonneg_right _ he.le
    exact (mul_le_of_le_one_right hj (by linarith)).trans (by linarith)
  have hc : (1-s)*(1-5*δ)*z*density (1-2*δ) δ s ≤ 2*δ*ε*density (1-2*δ) δ s := by
    by_cases h : density (1-2*δ) δ s = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_right _ (density_nonneg _ _ hd)
    have hcs := (density_band hd h).1
    have hx := (le_abs_self z).trans (h₁ (by linarith))
    have hn : 0 ≤ 1-5*δ := by linarith
    have hj : 0 ≤ 1-s := sub_nonneg.mpr hs.2.le
    apply (mul_le_mul_of_nonneg_left hx (mul_nonneg hj hn)).trans
    apply mul_le_mul_of_nonneg_right _ he.le
    exact (mul_le_of_le_one_right hj (by linarith)).trans (by linarith)
  unfold bend blend
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * δ)]
  linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*δ), hb, hc]

universe u
variable {X : Type u} [TopologicalSpace X]

/-- At low lapse only an upper bound is required. -/
def Endpoints (R : Region X) (k : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
    (∀ x, R.s x ≤ a → R.Z x ≤ k + ε) ∧
    (∀ x, 1-a ≤ R.s x → |R.Z x - k| ≤ ε)

def weight (R : Region X) (δ : ℝ) (x : X) : ℝ :=
  density δ δ (R.s x) * R.H x +
    2 * (density (1-4*δ) δ (R.s x) * R.H x) + density (1-2*δ) δ (R.s x) * R.H x

lemma Endpoints.estimate {R : Region X} (hk : Endpoints R k) (he : 0 < ε)
    (ha : 0 < a) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/10 ∧ 4*δ ≤ a ∧
    ∀ x, (1-R.s x) * bend δ (R.s x) * (R.Z x-k) * R.H x ≤ ε * weight R δ x := by
  obtain ⟨b,hb,h₀,h₁⟩ := hk _ he
  let δ := min (1/10) (min (a/4) (b/4))
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1/10 := min_le_left _ _
  have ha' : δ ≤ a/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hb' : δ ≤ b/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,hu,by linarith,fun x => ?_⟩
  have h := bend_estimate (z := R.Z x-k) hd hu he (R.range x)
    (fun hs => by linarith [h₀ x (by linarith)]) (fun hs => h₁ x (by linarith))
  exact (mul_le_mul_of_nonneg_right h (R.H_nn x)).trans_eq (by unfold weight; ring)

end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
