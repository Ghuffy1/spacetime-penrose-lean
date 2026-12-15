import JSPPenrose.HorizonPositiveRegion

/-! A continuous normalized energy on the original manifold, including possible interior zeros. -/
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

open Classical
variable {R : Potentials d}

def Potentials.Z (R : Potentials d) (m : ℝ) (x : X) : ℝ :=
  if x ∈ (𝓡∂ 3).interior X then R.quotient x else (1 / (4*m))^2

namespace PositiveRegion
variable (B : PositiveRegion S R i m)
include B

lemma continuous : Continuous (R.Z m) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ (𝓡∂ 3).interior X
  · apply (R.continuous (B.positive x hx) (B.bound hx)).congr_of_eventuallyEq
    filter_upwards [((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hx] with y hy
    exact ite_eq_left hy
  rw [← continuousWithinAt_univ,← union_compl_self ((𝓡∂ 3).interior X)]
  apply ContinuousWithinAt.union
  · change Tendsto (R.Z m) _ (𝓝 (R.Z m x))
    rw [show R.Z m x = (1 / (4*m))^2 from ite_eq_right hx]
    apply (B.approach hx).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ite_eq_left hy).symm
  · exact continuousWithinAt_const.congr (fun y hy => ite_eq_right hy) (ite_eq_right hx)

lemma initial_zero (x : X) (hx : x ∈ (𝓡∂ 3).interior X) (hn : R.N x = 0) :
    R.Z m x = 0 := by
  rw [Potentials.Z,ite_eq_left hx]
  exact R.null hx hn B.nonneg

lemma initial_low (x : X) (hn : R.N x = 0) : R.Z m x ≤ (1 / (4*m))^2 := by
  by_cases hx : x ∈ (𝓡∂ 3).interior X
  · rw [B.initial_zero x hx hn]; exact sq_nonneg _
  exact le_of_eq (ite_eq_right hx)

omit [T2Space X] in
lemma pull (y : M) : R.Z m (i y) = P.Z y := by
  have hy : i y ∈ Set.range i := Set.mem_range_self _
  rw [B.image] at hy
  exact (ite_eq_left hy.1).trans (B.toRestriction.value B.twist y)

variable [PreconnectedSpace X]

def ambient (hl : Tendsto R.quotient (cocompact X) (𝓝 ((1 / (4*m))^2))) :
    Ambient P X ((1 / (4*m))^2) where
  N := R.N
  Z := R.Z m
  I := (𝓡∂ 3).interior X
  j := i
  N_cont := R.regular.continuous
  Z_cont := B.continuous
  nonneg := B.nonneg
  below := B.below
  N_limit := B.limit
  Z_limit := hl.congr' (B.near.mono fun _ hx => (ite_eq_left hx).symm)
  low := B.initial_low
  interior_zero := B.initial_zero
  image := B.image
  near := B.near
  connected := manifoldInterior_isPreconnected
  pull_s := B.toRestriction.norm
  pull_Z := B.pull

end PositiveRegion
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
