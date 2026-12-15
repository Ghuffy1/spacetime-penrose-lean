import JSPPenrose.JetDirection

/-! Distributional differentiation of a smooth coefficient against an order zero component produces only first jet actions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


open scoped Instances
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {p : C(K,E)} {Ω : Set E} {R : ι → (E → ℝ) →ₗ[ℝ] ℝ}

variable {e : κ → E} {l : κ → E →L[ℝ] ℝ} {C : ι → κ → ι → E → ℝ}

variable {a : E} {g h : E → ℝ} {U V W : (E → ℝ) → ℝ} {c : ℝ}

lemma Lower.derivativeTerm (e : κ → E) (R : ι → (E → ℝ) →ₗ[ℝ] ℝ)
    (a : E) (Ω : Set E) (i : ι) (k : κ) (hh : ContDiff ℝ ∞ h) :
    Lower (lift e R) a Ω (fun g => R i (fun y => diff (e k) g y * h y)) := by
  have h₁ := (Lower.entry (lift e R) a Ω (i,some k)).multiply hh
  have h₂ := (Lower.entry (lift e R) a Ω (i,none)).multiply (diff_reg (e k) hh)
  apply (h₁.sub h₂).congr
  refine Eventually.of_forall fun r g hg => ?_
  rw [lift_some (hg.mul hh).reg,lift_none,← map_sub]
  apply congrArg (R i)
  change (diff (e k) (fun y => g y * h y) - _) = _
  rw [diff_mul _ hg.reg hh]
  funext y
  simp

lemma Lower.differentiate (e : κ → E) (k : κ) (h : Lower R a Ω U) :
    Lower (lift e R) a Ω (fun g => U (diff (e k) g)) := by
  obtain ⟨s,⟨c,hc,he⟩,hs⟩ := (h.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  have hh := Lower.sum Finset.univ (fun i _ => Lower.derivativeTerm e R a Ω i k (hc i))
  apply hh.congr
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)] with r hr
  intro g hg
  have ht := hg.diff (e k)
  exact (he _ ⟨ht.reg,ht.compact,fun y hy =>
    ⟨ball_subset_ball (le_of_lt hr) (ht.supp hy).1,(ht.supp hy).2⟩⟩).symm

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
