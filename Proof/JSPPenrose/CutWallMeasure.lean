import JSPPenrose.CutWallDomination

/-! Equality of limiting and physical area integrals on signed smooth functions supported where the wall height is regular. -/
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


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

open TopologicalSpace

namespace Joint

variable {s t : joint d e W}


variable [ConnectedSpace X] {hb : ((𝓡∂ 3).boundary X).Nonempty}

open SmoothInitialData


omit [ConnectedSpace X] in
lemma int_wall (d : SmoothInitialData X) (hf : Continuous f) :
    IntegrableOn f ((𝓡∂ 3).boundary X) d.surfaceAreaMeasure :=
  integrable_cut d d.boundarySurface hf

lemma AtWall.integral_le (h : AtWall hb t) (hg : BoundaryHeight d g)
    (hf : C∞ f) (hc : HasCompactSupport f) (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) :
    wallRead d f ≤ ∫ x, f x ∂μ t := by
  obtain ⟨η,he,hη,hrη,h₁⟩ := collar_test e hg (show IsCompact (tsupport f) from hc) hr
  have hs (x : X) (hx : x ∈ (𝓡∂ 3).boundary X) := h₁ x (Or.inr hx)
  have hm : (∫ x, η x ∂μ t) = wallRead d η :=
    (h.full hg he hη hrη hs).trans (h.wall_mass hs).symm
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hc
  let F := fun x => |B| * η x + f x
  have hF : C∞ F := (contMDiff_const.mul he.1).add hf
  have hp (x : X) : 0 ≤ F x := by
    unfold F
    by_cases hx : x ∈ tsupport f
    · rw [h₁ x (Or.inl hx),mul_one]
      have ht : -f x ≤ |B| := (neg_le_abs (f x)).trans ((hB x).trans (le_abs_self B))
      linarith only [ht]
    rw [image_eq_zero_of_notMem_tsupport hx,add_zero]
    exact mul_nonneg (abs_nonneg _) (he.2 x).1
  have ht : tsupport F ⊆ tsupport η := by
    apply closure_mono
    intro x hx hz
    have hz' : x ∉ tsupport f := fun ha => zero_ne_one
      ((show η x = 0 from hz).symm.trans (h₁ x (Or.inl ha)))
    exact hx (by simp [F,show η x = 0 from hz,image_eq_zero_of_notMem_tsupport hz'])
  have hl := h.lower hg hF hp
    (hη.of_isClosed_subset (isClosed_tsupport _) ht) (fun x hx => hrη x (ht hx))
  have h₀ := int_wall d he.1.continuous
  have h₂ := integrable_μ t he.1.continuous hη
  rw [wallRead,show F = (fun x => |B| * η x + f x) from rfl,
    integral_add (h₀.const_mul _) (int_wall d hf.continuous),
    integral_add (h₂.const_mul _) (integrable_μ t hf.continuous hc),
    integral_const_mul,integral_const_mul,hm] at hl
  exact le_of_add_le_add_left hl

theorem AtWall.integral (h : AtWall hb t) (hg : BoundaryHeight d g)
    (hf : C∞ f) (hc : HasCompactSupport f) (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) :
    (∫ x, f x ∂μ t) = wallRead d f := by
  apply le_antisymm _ (h.integral_le hg hf hc hr)
  have hs : tsupport (fun x => -f x) ⊆ tsupport f := by
    apply closure_mono
    exact fun x hx => fun h => hx (by simp [show f x = 0 from h])
  have hl := h.integral_le hg (f:=fun x => -f x) hf.neg hc.neg
    (fun x hx => hr x (hs hx))
  simpa only [wallRead,integral_neg,neg_le_neg_iff] using hl
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
