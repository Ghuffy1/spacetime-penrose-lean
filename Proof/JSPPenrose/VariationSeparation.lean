import JSPPenrose.VariationBounds

/-! Algebraic separation on bounded tests by the Riesz extension theorem. The functional is used only on bounded inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


variable {U : Submodule ℝ (ι → ℝ)}

def Forbidden (U : Submodule ℝ (ι → ℝ)) := ∀ f ∈ U, ¬ Positive f

lemma const_nonnegative (a : ι) (hU : Forbidden U)
    (x : constants a) (hx : x.val ∈ cone U) : 0 ≤ x.val.val a := by
  obtain ⟨g,hg,hh⟩ := hx
  by_contra! ht
  apply hU (-g) (U.neg_mem hg)
  refine ⟨-x.val.val a,neg_pos.mpr ht,fun i => neg_le_neg ?_⟩
  exact (hh i).trans_eq (x.property i)

lemma covers (a : ι) (U : Submodule ℝ (ι → ℝ)) (y : space ι) :
    ∃ x : constants a, x.val + y ∈ cone U := by
  obtain ⟨C,hC⟩ := (show Bdd y.val from y.property)
  refine ⟨⟨⟨fun _ => C,constant C⟩,fun _ => rfl⟩,0,U.zero_mem,?_⟩
  intro i
  change 0 ≤ C + y.val i
  linarith only [(abs_le.mp (hC i)).1]

theorem separate (a : ι) (hU : Forbidden U) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ, L (fun _ => 1) = 1 ∧
      (∀ f, Bdd f → (∀ i, 0 ≤ f i) → 0 ≤ L f) ∧
      ∀ f ∈ U, Bdd f → L f = 0 := by
  obtain ⟨G,hG,hp⟩ := riesz_extension (cone U)
    ((eval a).toPMap (constants a)) (const_nonnegative a hU) (covers a U)
  obtain ⟨L,hL⟩ := G.exists_extend
  have ht (x : space ι) : L x.val = G x := DFunLike.congr_fun hL x
  have he (f : ι → ℝ) (hf : Bdd f) (h : ∃ g ∈ U, ∀ i, g i ≤ f i) : 0 ≤ L f := by
    exact (hp ⟨f,hf⟩ h).trans_eq (ht ⟨f,hf⟩).symm
  refine ⟨L,(ht ⟨_,constant 1⟩).trans (hG ⟨⟨_,constant 1⟩,fun _ => rfl⟩),?_,?_⟩
  · intro f hf hn
    exact he f hf ⟨0,U.zero_mem,hn⟩
  intro f h hf
  apply le_antisymm _ (he f hf ⟨f,h,fun _ => le_rfl⟩)
  have hm : Bdd (-f) := by simpa using hf.smul (-1)
  have hl := he (-f) hm ⟨-f,U.neg_mem h,fun _ => le_rfl⟩
  simpa using hl

end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
