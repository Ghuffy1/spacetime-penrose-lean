import JSPPenrose.BrayRoundStereo
import JSPPenrose.EmbeddedSurface
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Global angular coordinates for compact connected surfaces.
The two stereographic lifts agree on their connected overlap and
therefore give a continuous section. Its composition with the covering
is the identity by uniqueness of lifts on the connected surface. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
open Set Filter Bundle Topology
open scoped unitInterval
open Manifold
open scoped Manifold ContDiff
local notation "S²" => SpatialUnitSphere
local notation "W" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (Module.finrank ℝ SpatialPoint = 2+1) := ⟨by simp [SpatialPoint]⟩

namespace SphereLift
variable {Y : Type*} [TopologicalSpace Y] {f : Y → S²}

theorem global_section (hf : IsCoveringMap f) (p : Y) :
    ∃ k : S² → Y, Continuous k ∧ k (f p) = p ∧ Function.RightInverse k f := by
  classical
  obtain ⟨x,y,hxy,hp⟩ := poles (f p)
  obtain ⟨g,hg,hgp,hg'⟩ := sheet hf hp.1
  obtain ⟨l,hl,hlp,hl'⟩ := sheet hf hp.2
  have he : EqOn g l (({x}ᶜ : Set S²) ∩ {y}ᶜ) :=
    hf.eqOn_of_comp_eqOn (overlap hxy) (hg.mono inter_subset_left)
      (hl.mono inter_subset_right) (fun z hz => (hg' z hz.1).trans (hl' z hz.2).symm)
      hp (hgp.trans hlp.symm)
  let k := fun z => if z ∈ ({x}ᶜ : Set S²) then g z else l z
  have hk₁ : EqOn k g {x}ᶜ := fun _ h => ite_eq_left h
  have hk₂ : EqOn k l {y}ᶜ := by
    intro z hz
    by_cases hx : z ∈ ({x}ᶜ : Set S²)
    · exact (hk₁ hx).trans (he ⟨hx,hz⟩)
    exact ite_eq_right hx
  have hu : ({x}ᶜ : Set S²) ∪ {y}ᶜ = univ := by
    ext z
    simp only [mem_union,mem_compl_iff,mem_singleton_iff,mem_univ,iff_true]
    by_cases hx : z = x
    · exact Or.inr (fun h => hxy (hx.symm.trans h))
    exact Or.inl hx
  refine ⟨k,?_,(hk₁ hp.1).trans hgp,?_⟩
  · apply continuousOn_univ.mp
    rw [← hu]
    exact (hg.congr hk₁).union_of_isOpen (hl.congr hk₂)
      isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl
  intro z
  have hz : z ∈ ({x}ᶜ : Set S²) ∪ {y}ᶜ := by rw [hu]; exact mem_univ _
  rcases hz with h|h
  · exact (congrArg f (hk₁ h)).trans (hg' z h)
  exact (congrArg f (hk₂ h)).trans (hl' z h)

theorem bijective [ConnectedSpace Y] (hf : IsCoveringMap f) : Function.Bijective f := by
  obtain ⟨p⟩ := ‹ConnectedSpace Y›.toNonempty
  obtain ⟨k,hk,hkp,hr⟩ := global_section hf p
  have he : k ∘ f = id := hf.eq_of_comp_eq (hk.comp hf.continuous) continuous_id
    (funext fun z => hr (f z)) p hkp
  have hl : Function.LeftInverse k f := congrFun he
  exact ⟨hl.injective,hr.surjective⟩

end SphereLift

theorem angular_global {Y : Type*} [TopologicalSpace Y] [ChartedSpace SurfacePoint Y]
    [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] {f : Y → SpatialUnitSphere}
    (h : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) :
    ∃ e : Y ≃ₘ⟮𝓡 2, 𝓡 2⟯ SpatialUnitSphere, (e : Y → SpatialUnitSphere) = f := by
  have hc : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.mp h.isLocalHomeomorph
  exact ⟨h.diffeomorphOfBijective (SphereLift.bijective hc),rfl⟩

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
