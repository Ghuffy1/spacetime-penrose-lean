import JSPPenrose.VariationFullPair

/-! Continuous area directions evaluated at the particular cut selected in the second separation. -/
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

variable [TopologicalSpace T] {t : T} {c s q : ℝ} {a : A → ℝ} {b : S → ℝ}
  {N : Multipliers U}

def OnCut (U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)) (c : ℝ) (t : T)
    (a : A → ℝ) (b : S → ℝ) (s q : ℝ) :=
  ∃ h : T → ℝ, Continuous h ∧ h t = s ∧ Direction U c a b h q

def Balance (N : Multipliers U) (c : ℝ) (t : T) : Prop :=
  ∀ ⦃a b s q⦄, OnCut U c t a b s q → 16 * Real.pi * q - c * s = N.active.L a - N.boundary.L b

lemma OnCut.bdd (H : OnCut U c t a b s q) : Bdd a := by
  obtain ⟨_,_,_,h⟩ := H
  exact h.bounds

lemma Balance.compact (H : Balance N c t) (D : OnCut U c t a b s 0) :
    N.active.L a + c * s = N.boundary.L b := by
  have he := H D
  linarith only [he]

lemma Balance.flat (H : Balance N c t) (D : OnCut U c t a 0 0 q) :
    N.active.L a = 16 * Real.pi * q := by
  have he := H D
  simpa only [map_zero,mul_zero,sub_zero] using he.symm

lemma Balance.kill (H : Balance N c t) {r : ℝ} (hr : r ≠ 0)
    (D : OnCut U c t (r • a) 0 0 0) : N.active.L a = 0 := by
  have he := H.flat D
  rw [map_smul,smul_eq_mul,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hr

lemma bdd_scale {r : ℝ} (hr : r ≠ 0) (h : Bdd (r • a)) : Bdd a := by
  simpa only [smul_smul,inv_mul_cancel₀ hr,one_smul] using h.smul r⁻¹

end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
