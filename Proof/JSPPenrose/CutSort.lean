import JSPPenrose.CutCompare

/-! Smooth approximations of pointwise minimum and maximum of transition functions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

def lo (ε : ℝ) (f g : X → ℝ) (x : X) := f x - approximation 0 ε (f x - g x)
def hi (ε : ℝ) (f g : X → ℝ) (x : X) := g x + approximation 0 ε (f x - g x)

lemma soft (hε : 0 < ε) (a b : ℝ) :
    let r := approximation 0 ε (a-b)
    min a b ≤ a-r ∧ a-r ≤ min a b + ε ∧
      max a b - ε ≤ b+r ∧ b+r ≤ max a b ∧ 0 ≤ r := by
  have hp := approximation_nonneg (level:=0) hε (a-b)
  have h := approximation_le_positivePart (level:=0) hε (a-b)
  have k := positivePart_sub_width_le_approximation (level:=0) hε (a-b)
  rw [sub_zero] at h k
  dsimp
  rcases le_total a b with h₀|h₀
  · rw [max_eq_right (sub_nonpos.mpr h₀)] at h k
    rw [min_eq_left h₀,max_eq_right h₀]
    refine ⟨?_,?_,?_,?_,hp⟩ <;> linarith
  rw [max_eq_left (sub_nonneg.mpr h₀)] at h k
  rw [min_eq_right h₀,max_eq_left h₀]
  refine ⟨?_,?_,?_,?_,hp⟩ <;> linarith

theorem sort (hε : 0 < ε) (hf : Admissible f) (hg : Admissible g) :
    Admissible (lo ε f g) ∧ Admissible (hi ε f g) := by
  have ha := (approximation_contDiff 0 ε).contMDiff.comp (hf.unit.1.sub hg.unit.1)
  have hc : HasCompactSupport (approximation 0 ε ∘ (f - g)) :=
    (hf.compact.sub hg.compact).comp_left (approximation_zero le_rfl hε)
  constructor
  · refine ⟨⟨hf.unit.1.sub ha,?_⟩,hf.compact.sub hc,?_⟩
    · intro y
      have h := soft hε (f y) (g y)
      exact ⟨(le_min (hf.unit.2 y).1 (hg.unit.2 y).1).trans h.1,
        (sub_le_self _ h.2.2.2.2).trans (hf.unit.2 y).2⟩
    intro y hy
    filter_upwards [hf.face y hy,hg.face y hy] with x hx hx'
    simp [lo,hx,hx',approximation_zero le_rfl hε]
  refine ⟨⟨hg.unit.1.add ha,?_⟩,hg.compact.add hc,?_⟩
  · intro y
    have h := soft hε (f y) (g y)
    exact ⟨(hg.unit.2 y).1.trans (le_add_of_nonneg_right h.2.2.2.2),
      h.2.2.2.1.trans (max_le (hf.unit.2 y).2 (hg.unit.2 y).2)⟩
  intro y hy
  filter_upwards [hf.face y hy,hg.face y hy] with x hx hx'
  simp [hi,hx,hx',approximation_zero le_rfl hε]

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
