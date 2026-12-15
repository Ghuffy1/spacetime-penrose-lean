import JSPPenrose.VariationSupport

/-! A probability multiplier on compact tests has nonempty support. A continuous objective constant on the support has that exact expectation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


variable [TopologicalSpace ι] [CompactSpace ι]

lemma continuous_bdd (hf : Continuous f) : Bdd f := by
  obtain ⟨C,hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact ⟨C,fun i => hC (f i) (mem_range_self i)⟩

namespace State
variable (M : State ι) (hu : M.mass = 1)
include hu

lemma supported : M.support.Nonempty := by
  by_contra hn
  obtain ⟨g,hg,h⟩ := M.suppress isCompact_univ fun i _ hi => hn ⟨i,hi⟩
  have ht := M.lower (continuous_bdd hg.1) (fun i => h i (mem_univ i))
  rw [hu,hg.2.2] at ht
  norm_num at ht

lemma vanishing (hf : Continuous f) (h : ∀ i ∈ M.support, f i = 0) : M.L f = 0 := by
  have hb := continuous_bdd hf
  obtain ⟨C,hC⟩ := hb
  have hp : 0 ≤ C := (abs_nonneg _).trans (hC (M.supported hu).choose)
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε he
  let K := {i | ε ≤ |f i|}
  have hK : IsCompact K := (isClosed_le continuous_const hf.abs).isCompact
  obtain ⟨g,hg,hs⟩ := M.suppress hK (by
    intro i hi ht
    exact he.not_ge (by simpa [h i ht] using (show ε ≤ |f i| from hi)))
  have hm : Bdd ((fun _ : ι => ε) + C • g : ι → ℝ) :=
    (constant ε).add ((continuous_bdd hg.1).smul C)
  have hx (i : ι) : |f i| ≤ ((fun _ : ι => ε) + C • g : ι → ℝ) i := by
    change |f i| ≤ ε + C * g i
    rcases le_total ε |f i| with hk|hk
    · exact (hC i).trans ((le_mul_of_one_le_right hp (hs i hk)).trans
        (le_add_of_nonneg_left he.le))
    exact hk.trans (le_add_of_nonneg_right (mul_nonneg hp (hg.2.1 i)))
  have hf' : Bdd f := ⟨C,hC⟩
  have hn : Bdd (-f) := by simpa using hf'.smul (-1)
  have h₁ := M.mono hf' hm fun i => (le_abs_self _).trans (hx i)
  have h₂ := M.mono hn hm fun i => (neg_le_abs _).trans (hx i)
  rw [map_add,State.fixed,hu,map_smul,hg.2.2,smul_zero] at h₁ h₂
  rw [map_neg] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

lemma concentrated (hf : Continuous f) (h : ∀ i ∈ M.support, f i = r) : M.L f = r := by
  have hl := M.vanishing hu (hf.sub (continuous_const (y := r))) (fun i hi => sub_eq_zero.mpr (h i hi))
  rw [map_sub,State.fixed,hu,mul_one] at hl
  exact sub_eq_zero.mp hl

end State
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
