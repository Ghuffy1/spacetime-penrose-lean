import JSPPenrose.KruskalOriginalChart

/-! Chart placement identifies the interior filter and recovers the graph throughout a relative neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {c : X → SpatialPoint} {A : X → Space}

namespace Placed
variable (H : D.Placed i x c)
include H

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma fills (hi : Function.Injective i) : map D.j (𝓝[D.side] D.p) = comap i (𝓝 x) := by
  apply le_antisymm (tendsto_comap_iff.mpr H.limit)
  have ht := (H.valid.self_of_nhds.reg.continuousAt.tendsto.comp (tendsto_comap (f := i)))
  rw [H.center] at ht
  have he := (tendsto_comap (f := i)).eventually H.covers
  have ha : Tendsto (c ∘ i) (comap i (𝓝 x)) (𝓝[D.side] D.p) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,he.mono fun y hy => (hy (Set.mem_range_self y)).1⟩
  have hb : Tendsto (D.j ∘ (c ∘ i)) (comap i (𝓝 x)) (map D.j (𝓝[D.side] D.p)) :=
    (show Tendsto D.j (𝓝[D.side] D.p) _ from le_rfl).comp ha
  have hc : Tendsto id (comap i (𝓝 x)) (map D.j (𝓝[D.side] D.p)) :=
    hb.congr' (he.mono fun y hy => hi (hy (Set.mem_range_self y)).2)
  rwa [tendsto_id'] at hc

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
theorem agrees (L : Atlas S m i) (E : Extension F i A) (hg : D.Extends (coords F) g) :
    A =ᶠ[𝓝 x] g ∘ c := by
  have ht := H.valid.self_of_nhds.reg.continuousAt.tendsto
  rw [H.center] at ht
  have he : ∀ᶠ y in 𝓝 x, y ∈ Set.range i → A y = g (c y) := by
    filter_upwards [H.covers,ht.eventually hg.2] with y hy hz
    intro hi
    obtain ⟨h₁,h₂⟩ := hy hi
    exact (congrArg A h₂.symm).trans ((E.inside _).trans (hz h₁).symm)
  filter_upwards [H.valid,ht.eventually hg.1,eventually_eventually_nhds.mpr he] with y hy h₁ h₂
  have hw := (h₁.continuousAt.comp hy.reg.continuousAt).tendsto
  have hf : ∃ᶠ z in 𝓝 y, z ∈ Set.range i := frequently_iff_neBot.mpr
    (mem_closure_iff_nhdsWithin_neBot.mp (L.dense.dense y))
  exact tendsto_nhds_unique_of_frequently_eq (E.cont.tendsto y) hw
    ((hf.and_eventually h₂).mono fun _ h => h.2 h.1)

end Placed

def PlacedAtlas (S : Slice P) (m : ℝ) (i : M → X) :=
  ∀ x ∉ Set.range i, ∃ (D : Patch S) (c : X → SpatialPoint),
    D.Placed i x c ∧ ((∃ f, D.RegularBranch m f) ∨ D.Bifurcate)

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
theorem PlacedAtlas.atlas (L : PlacedAtlas S m i) (hi : Topology.IsEmbedding i) : Atlas S m i := by
  refine ⟨hi,?_⟩
  intro x hx
  obtain ⟨D,c,H,h⟩ := L x hx
  exact ⟨D,h,H.fills hi.injective⟩

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
