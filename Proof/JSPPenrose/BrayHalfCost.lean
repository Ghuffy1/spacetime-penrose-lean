import JSPPenrose.BrayHalfCutTail

/-! Variation of the physical area under one decrement of the conformal factor. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfCostMeas : MeasurableSpace M := borel M
local instance BrayHalfCostBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {g : M → ℝ} {a d ε A B C L : ℝ}

theorem bound_on_near (D : SmoothInitialData M) (U : M → ℝ)
    (hne : ∃ f, Transition Ω f)
    (h : ∀ f, Transition Ω f → cost D U f ≤ area D Ω U + 1 →
      L ≤ B + C * (cost D U f - area D Ω U)) : L ≤ B := by
  by_contra! hn
  have hpos := sub_pos.mpr hn
  have hc : 0 < |C| + 1 := by positivity
  obtain ⟨f,hf,hlt⟩ := near D U hne (ε:=min 1 ((L-B)/(|C|+1))) (by positivity)
  have hl := (lt_min_iff.mp (sub_lt_iff_lt_add'.mpr hlt))
  have hC := (lt_div_iff₀' hc).mp hl.2
  have ha := h f hf (by linarith only [hl.1])
  linarith only [hC,ha,mul_le_mul_of_nonneg_right ((le_abs_self C).trans
    (le_add_of_nonneg_right zero_le_one)) (sub_nonneg.mpr (area_le D U hf))]

theorem lower_cost (D : SmoothInitialData M) (hf : Transition Ω f)
    (hu : Continuous U) (ha : 0 < a) (hl : ∀ x, a ≤ U x) :
    a ^ 4 * cost D (fun _ => 1) f ≤ cost D U f := by
  rw [← cost_scale D (U:=fun _ => a) (V:=fun _ => 1) (fun _ => (mul_one a).symm)]
  exact mono_cost D hf continuous_const hu (fun x => pow_le_pow_left₀ ha.le (hl x) _)

theorem near_bound (D : SmoothInitialData M) (hg : Transition Ω g)
    (hu : Continuous U) (ha : 0 < a) (hl : ∀ x, a ≤ U x) (hh : ∀ x, U x ^ 4 ≤ 1)
    (hf : Transition Ω f) (h : cost D U f ≤ area D Ω U + 1) :
    cost D (fun _ => 1) f ≤ (cost D (fun _ => 1) g + 1) / a ^ 4 := by
  rw [le_div_iff₀' (pow_pos ha _)]
  refine (lower_cost D hf hu ha hl).trans (h.trans ?_)
  exact add_le_add_left ((area_le D U hg).trans
    (mono_cost D hg hu continuous_const (fun x => by rw [one_pow]; exact hh x))) _

theorem power_loss {v u t : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hu : a ≤ u) (hv : v ≤ 1) (he : v = u+d*t) :
    v ^ 4 - u ^ 4 ≤ (4*d/a^4) * (u ^ 4 * t) := by
  have hu' : 0 ≤ u := ha.le.trans hu
  have hvu : u ≤ v := by rw [he]; exact le_add_of_nonneg_right (mul_nonneg hd ht)
  have hv' := hu'.trans hvu
  have hu₁ := hvu.trans hv
  have h₂ : v ^ 2 + u ^ 2 ≤ 2 := by
    linarith only [pow_le_one₀ hv' hv (n:=2),pow_le_one₀ hu' hu₁ (n:=2)]
  have h₄ : (v+u) * (v^2+u^2) ≤ 4 := by
    have hvu' : v+u ≤ 2 := by linarith only [hv,hu₁]
    linarith only [mul_le_mul hvu' h₂ (by positivity) (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = (d*t) * ((v+u)*(v^2+u^2)) := by rw [he]; ring
    _ ≤ d*t*4 := mul_le_mul_of_nonneg_left h₄ (mul_nonneg hd ht)
    _ = (4*d/a^4) * (a^4*t) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hu 4) ht) (by positivity)

theorem cost_loss (D : SmoothInitialData M) (hf : Transition Ω f) (hθ : Cutoff Ω θ)
    (hu : Continuous U) (hv : Continuous V)
    (ha : 0 < a) (hd : 0 ≤ d) (hl : ∀ x, a ≤ U x) (hh : ∀ x, V x ≤ 1)
    (he : ∀ x, V x = U x + d * θ x) :
    cost D V f - cost D U f ≤ (4*d/a^4) *
      ∫ x, (U x ^ 4 * θ x) * speed D f x ∂D.volume := by
  have h₁ := integrable_speed D hf (w:=fun x => V x ^ 4) (hv.pow 4)
  have h₂ := integrable_speed D hf (w:=fun x => U x ^ 4) (hu.pow 4)
  have h₃ := (integrable_speed D hf (w:=fun x => U x ^ 4 * θ x)
    ((hu.pow 4).mul hθ.smooth.continuous)).const_mul (4*d/a^4)
  unfold cost
  rw [← integral_sub h₁ h₂,← integral_const_mul]
  apply integral_mono (h₁.sub h₂) h₃
  intro x
  dsimp only [Pi.sub_apply]
  rw [← sub_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (power_loss ha hd (hθ.bounds x).1 (hl x) (hh x) (he x)) (speed_nonneg _ _ _)
end Diffuse

end JSPPenrose.BrayHalf

