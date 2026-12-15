import JSPPenrose.CutLevelMatch
import JSPPenrose.AMOuterMinBasic

/-! An increasing smooth cutoff for testing whether the sublevel has a nonzero interior flux. -/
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

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


namespace Rising

variable {k c A B : ℝ}

def rise (t : ℝ) := Real.exp t * Real.smoothTransition t

lemma smooth : ContDiff ℝ ∞ rise := Real.contDiff_exp.mul Real.smoothTransition.contDiff

lemma nonneg (t : ℝ) : 0 ≤ rise t :=
  mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _)

lemma positive : 0 < rise 1 := by
  rw [rise,Real.smoothTransition.one_of_one_le le_rfl,mul_one]
  exact Real.exp_pos _

lemma slope (t : ℝ) : rise t ≤ deriv rise t := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have he := ((Real.hasDerivAt_exp t).mul
    ((hs.differentiable (by simp) t).hasDerivAt)).deriv
  change Real.exp t * Real.smoothTransition t ≤ deriv (Real.exp * Real.smoothTransition) t
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le
    Real.smoothTransition.monotone.deriv_nonneg)

lemma flat (ht : t < 0) : rise t = 0 ∧ deriv rise t = 0 := by
  have he : rise =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [gt_mem_nhds ht] with s hs
    rw [rise,Real.smoothTransition.zero_of_nonpos hs.le,mul_zero]
  exact ⟨he.eq_of_nhds,by rw [he.deriv_eq,deriv_const]⟩

lemma good (hB : 2 * |A| < B) (ha : 1/2 ≤ a) :
    0 ≤ rise t * A + a * (deriv rise t * B) ∧
      (0 < rise t → 0 < rise t * A + a * (deriv rise t * B)) := by
  have hp := nonneg t
  have hb : 0 < B := lt_of_le_of_lt (by positivity) hB
  have h₀ : 0 < A + 1/2*B := by linarith only [hB,neg_le_abs A]
  have h : rise t * (A + 1/2*B) ≤ rise t * A + a * (deriv rise t * B) := by
    have hl := mul_le_mul ha (mul_le_mul_of_nonneg_right (slope t) hb.le)
      (mul_nonneg hp hb.le) (by linarith only [ha] : 0 ≤ a)
    linarith only [hl]
  exact ⟨(mul_nonneg hp h₀.le).trans h,fun ht => (mul_pos ht h₀).trans_le h⟩

def height (g η : X → ℝ) (k : ℝ) (x : X) := k*g x + 2*η x - 1

def test (g η : X → ℝ) (k : ℝ) (x : X) := rise (height g η k x) * η x

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma height_smooth (hg : C∞ g) (he : C∞ η) (k : ℝ) : C∞ (height g η k) :=
  ((contMDiff_const.mul hg).add (contMDiff_const.mul he)).sub contMDiff_const

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma test_smooth (hg : C∞ g) (he : C∞ η) (k : ℝ) : C∞ (test g η k) :=
  (smooth.contMDiff.comp (height_smooth hg he k)).mul he

end Rising
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
