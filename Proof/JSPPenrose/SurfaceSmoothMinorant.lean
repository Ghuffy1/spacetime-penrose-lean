module

public import JSPPenrose.EmbeddedSurfaceMetric
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered

/-!
A nonzero nonnegative continuous function on a compact smooth surface
dominates a nonzero nonnegative smooth function. Order comparison then
transfers strict positivity from smooth inputs to continuous inputs.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Manifold Set
open scoped ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_smooth_nonzero_minorant (source : C(S, ℝ))
    (hnonnegative : ∀ point, 0 ≤ source point) (hnonzero : source ≠ 0) :
    ∃ minorant : C(S, ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ minorant ∧
      (∀ point, 0 ≤ minorant point) ∧ minorant ≠ 0 ∧
      ∀ point, minorant point ≤ source point := by
  classical
  have hexists : ∃ point, source point ≠ 0 := by
    by_contra! hzero
    apply hnonzero
    ext point
    exact hzero point
  obtain ⟨point, hpoint⟩ := hexists
  have hpositive : 0 < source point := lt_of_le_of_ne (hnonnegative point) hpoint.symm
  let scale : ℝ := source point / 2
  have hscale : 0 < scale := by dsimp only [scale]; positivity
  let neighborhood : Set S := {other | scale < source other}
  have hopen : IsOpen neighborhood := isOpen_lt continuous_const source.continuous
  have hpointNeighborhood : point ∈ neighborhood := by
    change source point / 2 < source point
    linarith
  have hdisjoint : Disjoint neighborhoodᶜ ({point} : Set S) := by
    apply Set.disjoint_left.mpr
    intro other houtside hsingleton
    have hequal : other = point := mem_singleton_iff.mp hsingleton
    subst other
    exact houtside hpointNeighborhood
  obtain ⟨cutoff, hcutoffZero, hcutoffOne, hcutoffRange⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (𝓡 2) (n := ⊤)
      hopen.isClosed_compl isClosed_singleton hdisjoint
  have hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun other => scale * cutoff other) :=
    contMDiff_const.mul cutoff.contMDiff
  let minorant : C(S, ℝ) := ⟨fun other => scale * cutoff other, hsmooth.continuous⟩
  refine ⟨minorant, hsmooth, ?_, ?_, ?_⟩
  · intro other
    exact mul_nonneg hscale.le (hcutoffRange other).1
  · intro hzero
    have hvalue : minorant point = 0 := congrArg (fun function : C(S, ℝ) => function point) hzero
    have hone : cutoff point = 1 := hcutoffOne (mem_singleton point)
    change scale * cutoff point = 0 at hvalue
    rw [hone, mul_one] at hvalue
    exact hscale.ne' hvalue
  · intro other
    change scale * cutoff other ≤ source other
    by_cases hother : other ∈ neighborhood
    · exact (mul_le_mul_of_nonneg_left (hcutoffRange other).2 hscale.le).trans
        ((mul_one scale).le.trans hother.le)
    · have hzero : cutoff other = 0 := hcutoffZero hother
      rw [hzero, mul_zero]
      exact hnonnegative other

theorem positive_on_continuous_inputs_of_positive_on_smooth
    (operator : C(S, ℝ) → C(S, ℝ))
    (hmonotone : ∀ first second : C(S, ℝ), (∀ point, first point ≤ second point) →
      ∀ point, operator first point ≤ operator second point)
    (hpositiveSmooth : ∀ source : C(S, ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ source →
      (∀ point, 0 ≤ source point) → source ≠ 0 → ∀ point, 0 < operator source point)
    (source : C(S, ℝ)) (hnonnegative : ∀ point, 0 ≤ source point) (hnonzero : source ≠ 0) :
    ∀ point, 0 < operator source point := by
  obtain ⟨minorant, hsmooth, hminorantNonnegative, hminorantNonzero, hminorant⟩ :=
    exists_smooth_nonzero_minorant source hnonnegative hnonzero
  intro point
  exact (hpositiveSmooth minorant hsmooth hminorantNonnegative hminorantNonzero point).trans_le
    (hmonotone minorant source hminorant point)

end

end JSPPenrose.SurfaceCalculus
