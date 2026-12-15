import JSPPenrose.TwistFaceScalar

/-! Fourth order control obtained from a product of two functions with zero first jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  {x : X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable {f g h k : X → ℝ}

def Fourth (f g : X → ℝ) (x : X) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, |f y| ≤ C * g y ^ 4

lemma ControlledBy.fourth (hf : ControlledBy f g x) (hh : ControlledBy h g x) :
    Fourth (fun y => f y * h y) g x := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,fb⟩ := hh
  refine ⟨a*b,by positivity,?_⟩
  filter_upwards [fa,fb] with y h₁ h₂
  rw [abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma Fourth.plus (hf : Fourth f g x) (hh : Fourth h g x) :
    Fourth (fun y => f y + h y) g x := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,fb⟩ := hh
  refine ⟨a+b,by positivity,?_⟩
  filter_upwards [fa,fb] with y h₁ h₂
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

lemma Fourth.sum {ι : Type*} [Fintype ι] {F : ι → X → ℝ} (hf : ∀ i, Fourth (F i) g x) :
    Fourth (fun y => ∑ i, F i y) g x := by
  classical
  suffices hi : ∀ s : Finset ι, Fourth (fun y => ∑ i ∈ s, F i y) g x from hi Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,one_pos,Eventually.of_forall fun y => ?_⟩
    simp only [Finset.sum_empty,abs_zero,one_mul]
    positivity
  | @insert i s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (hf i).plus ih

lemma Fourth.congr (hf : Fourth f g x) (he : ∀ᶠ y in 𝓝 x, h y = f y) : Fourth h g x := by
  obtain ⟨a,ha,fa⟩ := hf
  refine ⟨a,ha,?_⟩
  filter_upwards [fa,he] with y hy hy'
  exact hy' ▸ hy

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
