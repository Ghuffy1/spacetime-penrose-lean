import JSPPenrose.HorizonSeparation

/-! Conditional proper closed embedding of the entire original space, including regular and bifurcating horizons. -/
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

variable {X : Type*} [TopologicalSpace X] {i : M → X} {x : X}

variable {A : X → Space} {k : ℝ}

lemma Attached.horizon_zero {B : Ambient P X k} (H : D.Attached m B.j x) : B.N x = 0 := by
  have he : D.Extends P.s D.N := ⟨D.regular_N,D.on_side.mono fun _ ht hp => (ht hp).2.1⟩
  exact (H.value he B.N_cont B.pull_s).trans (norm_zero_at_patch H.branch)

theorem Extension.proper {B : Ambient P X k} (E : Extension F B.j A) (h : P.Calibrated m)
    (L : Atlas S m B.j) : IsProperMap A := by
  apply Kruskal.proper E.cont (fun x => ⟨B.nonneg x,B.below x⟩) B.N_limit
  intro y
  by_cases hy : y ∈ Set.range B.j
  · obtain ⟨z,rfl⟩ := hy
    rw [B.pull_s]
    exact E.product_inside h.mass z
  obtain ⟨D,H⟩ := L.patches y hy
  rw [H.horizon_zero,E.outside_zero h L hy,Kruskal.capacity,mul_zero]

structure ClosedGraph (F : Static.Isotropic.Realization S C) (i : M → X) (A : X → Space)
    : Prop extends Extension F i A where
  embedding : Topology.IsClosedEmbedding A
  proper : IsProperMap A
  exterior : ∀ z, (A (i z)).1.1 < 0 ∧ 0 < (A (i z)).1.2 ∧ ‖(A (i z)).2‖ = 1
  horizon : ∀ x ∉ Set.range i, AtHorizon (A x)
  local_graph : ∀ x ∉ Set.range i, ∃ (D : Patch S) (g : SpatialPoint → Space), D.Attached m i x ∧
    D.Extends (coords F) g ∧ g D.p = A x ∧ Function.Injective (fderiv ℝ g D.p) ∧
    ∀ v, D.G D.p v v = square m 0 (fderiv ℝ g D.p v)

theorem Extension.exterior {A : X → Space} (E : Extension F i A) (hm : 0 < m) (z : M) :
    (A (i z)).1.1 < 0 ∧ 0 < (A (i z)).1.2 ∧ ‖(A (i z)).2‖ = 1 := by
  rw [E.inside,coords_event F hm]
  have hw : 0 < Kruskal.weight (P.L z) :=
    mul_pos (Kruskal.factor_pos (P.bounds z).2) (P.positive _)
  exact ⟨neg_neg_of_pos (mul_pos hw (Real.exp_pos _)),mul_pos hw (Real.exp_pos _),C.unit hm z⟩

theorem close [T2Space X] {B : Ambient P X k} (F : Static.Isotropic.Realization S C)
    (h : P.Calibrated m) (L : Atlas S m B.j) :
    ∃ A, ClosedGraph F B.j A := by
  obtain ⟨A,E⟩ := L.extend F h
  have hp := E.proper (B := B) h L
  refine ⟨A,E,.of_continuous_injective_isClosedMap E.cont (E.injective h L) hp.isClosedMap,
    hp,E.exterior h.mass,?_,?_⟩
  · intro x hx
    obtain ⟨D,H⟩ := L.patches x hx
    exact E.edge h H
  intro x hx
  obtain ⟨D,H⟩ := L.patches x hx
  obtain ⟨g,hg,_⟩ := kruskal_extension F h H.branch
  have hn := norm_zero_at_patch H.branch
  exact ⟨D,g,H,hg,(H.value hg E.cont E.inside).symm,immersion h.mass hn hg,
    seam_pullback h.mass hn hg⟩

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
