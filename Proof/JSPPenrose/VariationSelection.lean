import JSPPenrose.VariationConcentration
import JSPPenrose.VariationNormal

/-! Compact selection of a good minimizing cut with largest enclosed volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


variable {A S T : Type*}
variable {U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)}

variable {I : Type*} [TopologicalSpace T] {c : ℝ}

structure Detects (U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)) (c : ℝ) (D : I → T → ℝ) : Prop where
  regular : ∀ i, Continuous (D i)
  sign : ∀ i x, 0 ≤ D i x
  test : ∀ i, Approx U c (D i)

def Good (D : I → T → ℝ) := {t | ∀ i, D i t = 0}

def Maximal (D : I → T → ℝ) (V : T → ℝ) (t : T) :=
  t ∈ Good D ∧ ∀ x ∈ Good D, V x ≤ V t

namespace Detects
variable {D : I → T → ℝ} (H : Detects U c D)
include H

lemma closed : IsClosed (Good D) := by
  have h : Good D = ⋂ i, {t | D i t = 0} := by ext t; simp [Good]
  rw [h]
  exact isClosed_iInter fun i => isClosed_eq (H.regular i) continuous_const

lemma good (hc : 0 < c) (M : Multipliers U) : M.area.support ⊆ Good D := by
  intro t ht i
  exact ht _ ⟨H.regular i,H.sign i,M.normal hc (H.test i)⟩

variable [CompactSpace T]

lemma select (hc : 0 < c) (M : Multipliers U) {V : T → ℝ} (hV : Continuous V) :
    ∃ t, Maximal D V t := by
  have hn : (Good D).Nonempty := (M.area.supported M.unit).mono (H.good hc M)
  obtain ⟨t,ht,h⟩ := H.closed.isCompact.exists_isMaxOn hn hV.continuousOn
  exact ⟨t,ht,fun x hx => h hx⟩

theorem choose [Nonempty T] (hc : 0 < c) (h : Strong U) (hf : Forbidden U)
    {V : T → ℝ} (hV : Continuous V) : ∃ t, Maximal D V t := by
  obtain ⟨M⟩ := multiplier h hf
  exact H.select hc M hV

end Detects
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
