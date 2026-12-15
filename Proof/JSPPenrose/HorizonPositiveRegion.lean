import JSPPenrose.HorizonLimitEnergy
import JSPPenrose.InteriorPatchEnergy

/-! The positive static region fills an interior neighborhood of the horizon. -/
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



variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {R : Potentials d}

def SignedFaces (S : Slice P) (i : M → X) (m : ℝ) :=
  ∀ x ∉ (𝓡∂ 3).interior X, ∃ (D : Patch S) (c : X → SpatialPoint)
    (future : Bool) (K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ),
    D.Placed i x c ∧ D.BoundaryLaws m future K

structure PositiveRegion (S : Slice P) (R : Potentials d) (i : M → X) (m : ℝ)
    extends Restriction S R i where
  mass : 0 < m
  positive : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x
  nonneg : ∀ x, 0 ≤ R.N x
  image : Set.range i = (𝓡∂ 3).interior X ∩ {x | 0 < R.N x}
  limit : Tendsto R.N (cocompact X) (𝓝 1)
  twist : S.twistFree
  face : SignedFaces S i m

namespace PositiveRegion
variable (B : PositiveRegion S R i m)
include B

lemma bound (hx : x ∈ (𝓡∂ 3).interior X) : R.N x < 1 := by
  rcases (B.nonneg x).eq_or_lt with h|h
  · rw [← h]; norm_num
  have he : x ∈ Set.range i := by rw [B.image]; exact ⟨hx,h⟩
  obtain ⟨y,rfl⟩ := he
  rw [B.toRestriction.norm]
  exact (P.bounds _).2

lemma vanishes (hx : x ∉ (𝓡∂ 3).interior X) : R.N x = 0 := by
  obtain ⟨_,_,_,_,H,h⟩ := B.face x hx
  exact h.value H B.toRestriction

lemma below (x : X) : R.N x < 1 := by
  by_cases hx : x ∈ (𝓡∂ 3).interior X
  · exact B.bound hx
  rw [B.vanishes hx]
  norm_num

lemma near : ∀ᶠ x in cocompact X, x ∈ (𝓡∂ 3).interior X := by
  filter_upwards [B.limit.eventually_const_lt (by norm_num : (0:ℝ) < 1)] with x hx
  by_contra hn
  exact hx.ne (B.vanishes hn).symm

variable [T2Space X]

lemma inside (x : X) (hx : x ∈ (𝓡∂ 3).interior X) (ha : x ∉ Set.range i) :
    R.quotient x = 0 := by
  apply R.null hx _ B.nonneg
  exact le_antisymm (le_of_not_gt fun h => ha (by rw [B.image]; exact ⟨hx,h⟩)) (B.nonneg x)

lemma approach (hx : x ∉ (𝓡∂ 3).interior X) :
    Tendsto R.quotient (𝓝[(𝓡∂ 3).interior X] x) (𝓝 ((1 / (4*m))^2)) := by
  obtain ⟨D,c,f,K,H,h⟩ := B.face x hx
  have he : Tendsto R.quotient (𝓝[Set.range i] x) (𝓝 ((1 / (4*m))^2)) :=
    h.quotient B.mass H B.toRestriction B.twist
  have hn : (𝓝[Set.range i] x).NeBot := by
    have := D.side_neBot
    rw [nhdsWithin,← map_comap,← H.fills B.openMap.injective]
    infer_instance
  have hs : Set.range i ⊆ (𝓡∂ 3).interior X := by rw [B.image]; exact inter_subset_left
  have hc : ContinuousOn R.quotient ((𝓡∂ 3).interior X) :=
    fun y hy => (R.continuous (B.positive _ hy) (B.bound hy)).continuousWithinAt
  have hm := B.mass
  have hi := fills_inner_patch hs hn (by positivity : 0 < (1 / (4*m))^2) hc B.inside he
  apply he.mono_left
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (eventually_nhdsWithin_iff.mpr hi))

end PositiveRegion
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
