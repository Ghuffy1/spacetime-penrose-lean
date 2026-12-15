import JSPPenrose.HorizonNormalizedEnergy

/-! The calibrated exterior and the full original realization from the positive region and its end. -/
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



variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {R : Potentials d}
namespace PositiveRegion
variable (B : PositiveRegion S R i m)
include B

omit [T2Space X] in
lemma at_infinity : ∀ᶠ x in cocompact X, x ∈ Set.range i := by
  filter_upwards [B.near,B.limit.eventually_const_lt (by norm_num : (0:ℝ) < 1)] with x hx hn
  rw [B.image]
  exact ⟨hx,hn⟩

variable (hl : Tendsto P.Z (comap i (cocompact X)) (𝓝 ((1/(4*m))^2)))
include hl

omit [T2Space X] in
lemma asymptotic : Tendsto R.quotient (cocompact X) (𝓝 ((1 / (4*m))^2)) := by
  have hh : map i (comap i (cocompact X)) = cocompact X :=
    (map_comap _ i).trans (inf_eq_left.mpr (le_principal_iff.mpr B.at_infinity))
  rw [← hh,tendsto_map'_iff]
  exact hl.congr' (Eventually.of_forall fun y => (B.toRestriction.value B.twist y).symm)

variable [PreconnectedSpace X] [NoncompactSpace X] [SigmaCompactSpace M]

theorem whole : Set.range i = (𝓡∂ 3).interior X := by
  have hm := B.mass
  exact (B.ambient (B.asymptotic hl)).whole_interior (by positivity)

theorem atlas : Patch.PlacedAtlas S m i := by
  intro x hx
  rw [B.whole hl] at hx
  obtain ⟨D,c,f,K,H,h⟩ := B.face x hx
  exact ⟨D,c,H,h.branches B.mass⟩


theorem calibrate : P.Calibrated m :=
  (B.ambient (B.asymptotic hl)).calibrate B.mass

theorem rigidity [Nonempty M] (J : (cone P (B.calibrate hl)).EuclideanEnd) :
    ∃ A, Patch.Realizes d m A :=
  (B.ambient (B.asymptotic hl)).schwarzschild B.mass J S B.twist
    (B.toRestriction.original (B.whole hl)) (B.atlas hl)

end PositiveRegion
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
