import JSPPenrose.AreaRigidity

/-! Linear projection to a subspace preserving a second prescribed subspace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts

lemma adapted {V : Type*} [AddCommGroup V] [Module ℝ V] (P Q : Submodule ℝ V) :
    ∃ pr : V →ₗ[ℝ] V, (∀ x, pr x ∈ P) ∧ (∀ x ∈ P, pr x = x) ∧ (∀ x ∈ Q, pr x ∈ Q) := by
  obtain ⟨A,hA⟩ := (P ⊓ Q).exists_isCompl
  obtain ⟨B,hB⟩ := (P ⊔ Q).exists_isCompl
  let K := Q ⊓ A ⊔ B
  have hq (x : V) (hx : x ∈ Q) : ∃ y ∈ P ⊓ Q, ∃ z ∈ Q ⊓ A, y + z = x := by
    obtain ⟨y,z,hy,hz,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hA.codisjoint x
    exact ⟨y,hy,z,⟨(Q.add_mem_iff_right hy.2).mp hx,hz⟩,rfl⟩
  have h : IsCompl P K := by
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x hx hk
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hk
      have hw : z ∈ P ⊔ Q := by
        have he : y + z ∈ P ⊔ Q := Submodule.mem_sup_left hx
        exact ((P ⊔ Q).add_mem_iff_right (show y ∈ P ⊔ Q from
          Submodule.mem_sup_right hy.1)).mp he
      have hz' := Submodule.disjoint_def.mp hB.disjoint z hw hz
      rw [hz',add_zero] at hx ⊢
      exact Submodule.disjoint_def.mp hA.disjoint y ⟨hx,hy.1⟩ hy.2
    apply Submodule.codisjoint_iff_exists_add_eq.mpr
    intro x
    obtain ⟨y,z,hy,hz,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hB.codisjoint x
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨i,hi,j,hj,rfl⟩ := hq v hv
    exact ⟨u+i,j+z,P.add_mem hu hi.1,Submodule.mem_sup.mpr ⟨_,hj,_,hz,rfl⟩,by abel⟩
  refine ⟨P.projection K h,Submodule.projection_apply_mem h,
    fun x hx => Submodule.projection_apply_of_mem_left h hx,?_⟩
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := hq x hx
  rw [map_add,Submodule.projection_apply_of_mem_left h hy.1,
    (Submodule.projection_apply_eq_zero_iff h).mpr (Submodule.mem_sup_left hz),add_zero]
  exact hy.2


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
