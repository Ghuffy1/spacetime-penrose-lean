import JSPPenrose.HorizonRegularEnergy
import JSPPenrose.HorizonZeroEnergy
import JSPPenrose.HorizonRestrictedTrace

/-! Normalization of the energy on approach to the horizon from the positive region. -/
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

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {A : X → Space}

variable {R : Potentials d} {c : X → SpatialPoint}
  {K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ}

namespace BoundaryLaws
variable (B : D.BoundaryLaws m future K)
include B

lemma norm : Tendsto (P.s ∘ D.j) (𝓝[D.side] D.p) (𝓝 0) := by
  obtain ⟨ν,H⟩ := B.laws.self_of_nhds D.face
  rw [← H.zero]
  apply D.regular_N.self_of_nhds.continuousAt.continuousWithinAt.tendsto.congr'
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [D.on_side] with y hy ht
  exact (hy ht).2.1

lemma energy (hm : 0 < m) :
    Tendsto (P.W ∘ D.j) (𝓝[D.side] D.p) (𝓝 ((kappa m)^2)) := by
  rcases B.lapse with h|h
  · exact regular_energy (B.first h hm)
  obtain ⟨a,Y,hf⟩ := factors (B.second_face hm h)
  obtain ⟨ν,H⟩ := B.laws.self_of_nhds D.face
  exact zero_energy hf H h

lemma normalized (hm : 0 < m) :
    Tendsto (P.Z ∘ D.j) (𝓝[D.side] D.p) (𝓝 ((kappa m)^2)) := by
  have hd := ((tendsto_const_nhds (x := (1:ℝ))).sub B.norm).pow 4
  have he := (B.energy hm).div hd (by norm_num)
  norm_num at he
  exact he

lemma value (H : D.Placed i x c) (O : Restriction S R i) : R.N x = 0 := by
  have := D.side_neBot
  exact tendsto_nhds_unique_of_eventuallyEq
    ((R.regular.continuous.continuousAt.tendsto).comp H.limit) B.norm
    (Eventually.of_forall fun y => O.norm (D.j y))

lemma quotient (hm : 0 < m) (H : D.Placed i x c) (O : Restriction S R i)
    (ht : S.twistFree) :
    Tendsto R.quotient (𝓝[Set.range i] x) (𝓝 ((kappa m)^2)) := by
  rw [nhdsWithin,← map_comap,← H.fills O.openMap.injective,tendsto_map'_iff,
    tendsto_map'_iff]
  apply (B.normalized hm).congr'
  exact Eventually.of_forall fun y => (O.value ht (D.j y)).symm

end BoundaryLaws
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
