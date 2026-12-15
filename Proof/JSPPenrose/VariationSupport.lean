import JSPPenrose.VariationState

/-! Support of a positive functional defined on bounded tests. Compactness turns local vanishing into a single dominating test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


namespace State
variable [TopologicalSpace ι] (M : State ι)

def Null (f : ι → ℝ) := Continuous f ∧ (∀ x, 0 ≤ f x) ∧ M.L f = 0

def support : Set ι := {x | ∀ f, M.Null f → f x = 0}

lemma closed_support : IsClosed M.support := by
  have he : M.support = ⋂ f : {f // M.Null f}, {x | f.val x = 0} := by
    ext x
    simp [support]
  rw [he]
  exact isClosed_iInter fun f => isClosed_eq f.property.1 continuous_const

lemma rescale {x : ι} (hx : x ∉ M.support) :
    ∃ g, M.Null g ∧ 1 < g x := by
  change ¬ ∀ f, M.Null f → f x = 0 at hx
  push Not at hx
  obtain ⟨f,⟨hf,hn,hz⟩,h⟩ := hx
  have hp := (hn x).lt_of_ne h.symm
  let c := 2 / f x
  have hc : 0 ≤ c := by unfold c;positivity
  refine ⟨c • f,⟨continuous_const.smul hf,fun y => mul_nonneg hc (hn y),?_⟩,?_⟩
  · rw [map_smul,hz,smul_zero]
  change 1 < 2 / f x * f x
  rw [div_mul_cancel₀ _ hp.ne']
  norm_num

lemma suppress {K : Set ι} (hK : IsCompact K) (hs : ∀ x ∈ K, x ∉ M.support) :
    ∃ g, M.Null g ∧ ∀ x ∈ K, 1 ≤ g x := by
  let I := {f // M.Null f}
  let U (i : I) := {x | 1 < i.val x}
  have h : K ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨f,hf,hx⟩ := M.rescale (hs x hx)
    exact mem_iUnion.mpr ⟨⟨f,hf⟩,hx⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U
    (fun i => isOpen_lt continuous_const i.property.1) h
  refine ⟨∑ i ∈ s, i.val,⟨?_,?_,?_⟩,?_⟩
  · simp only [show (∑ i ∈ s, i.val) = (fun x => ∑ i ∈ s, i.val x) by funext x;rw [Finset.sum_apply]]
    exact continuous_finsetSum s fun i _ => i.property.1
  · intro x
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => i.property.2.1 _
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => i.property.2.2
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs hx)
  rw [Finset.sum_apply]
  exact (show 1 < i.val x from hx).le.trans
    (Finset.single_le_sum (f := fun i : I => i.val x) (fun j _ => j.property.2.1 x) hi)

end State
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
