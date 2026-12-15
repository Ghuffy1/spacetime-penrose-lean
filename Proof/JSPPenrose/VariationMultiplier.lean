import JSPPenrose.VariationSeparation
import JSPPenrose.VariationSplit

/-! The strict constraint direction forces a nonzero area multiplier. The result applies to arbitrary bounded tests. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


variable {A S T : Type*}


def Strong (U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)) :=
  ∃ (a : A → ℝ) (s : S → ℝ) (t : T → ℝ),
    join a (join s t) ∈ U ∧ Bdd a ∧ Bdd s ∧ Bdd t ∧ Positive a ∧ Positive s

structure Multipliers (U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)) where
  active : State A
  boundary : State S
  area : State T
  unit : area.mass = 1
  balance : ∀ a s t, join a (join s t) ∈ U → Bdd a → Bdd s → Bdd t →
    active.L a + (boundary.L s + area.L t) = 0

variable {U : Submodule ℝ ((A ⊕ S ⊕ T) → ℝ)}
variable {M : State (A ⊕ S ⊕ T)}

lemma positive_area (h : Strong U) (hu : M.mass = 1)
    (kill : ∀ f ∈ U, Bdd f → M.L f = 0) : 0 < M.second.second.mass := by
  obtain ⟨a,s,t,hg,ha,hs,ht,⟨α,hα,h₁⟩,⟨β,hβ,h₂⟩⟩ := h
  have hz := kill _ hg (ha.join (hs.join ht))
  rw [M.split,M.second.split] at hz
  rw [M.split_mass,M.second.split_mass] at hu
  by_contra! hn
  have he := le_antisymm hn M.second.second.nonnegative
  rw [M.second.second.zero ht he,add_zero] at hz
  have ha' := M.first.lower ha h₁
  have hs' := M.second.first.lower hs h₂
  have hf : 0 ≤ M.first.L a := (mul_nonneg hα.le M.first.nonnegative).trans ha'
  have hk : 0 ≤ M.second.first.L s := (mul_nonneg hβ.le M.second.first.nonnegative).trans hs'
  have hm : M.first.mass ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [ha',hz,hk]) hα
  have hm' : M.second.first.mass ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith only [hs',hz,hf]) hβ
  linarith only [hm,hm',he,hu]

theorem multiplier [Nonempty T] (h : Strong U) (hf : Forbidden U) :
    Nonempty (Multipliers U) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨L,hu,hp,hk⟩ := separate (Sum.inr (Sum.inr t₀)) hf
  let M : State (A ⊕ S ⊕ T) := ⟨L,hp⟩
  have ht := positive_area (M := M) h hu hk
  let c := M.second.second.mass⁻¹
  have hc : 0 ≤ c := (inv_pos.mpr ht).le
  refine ⟨⟨M.first.scale c hc,M.second.first.scale c hc,M.second.second.probability ht,
    M.second.second.probability_mass ht,?_⟩⟩
  intro a s t hg ha hs hb
  have hz : M.L _ = 0 := hk _ hg (ha.join (hs.join hb))
  rw [M.split,M.second.split] at hz
  change c * M.first.L a + (c * M.second.first.L s + c * M.second.second.L t) = 0
  rw [← mul_add,← mul_add,hz,mul_zero]

end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
