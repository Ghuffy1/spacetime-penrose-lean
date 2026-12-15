module
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import JSPPenrose.ReflectedHolderFields
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
Upper C1 matrix and vector fields have Lipschitz signed reflections near
a flat-face point when their odd components vanish on the face.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NeumannReflection

noncomputable section
set_option maxHeartbeats 1400000

open Filter Metric Set
open scoped ContDiff NNReal Topology

theorem exists_reflected_fields_lipschitz
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius : ℝ) (houter : 0 < outerRadius)
    (principal : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (forcing : SpatialPoint → SpatialPoint)
    (hprincipal : ContDiffWithinAt ℝ 1 principal (closedUpperHalfSpace normal) base)
    (hforcing : ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace normal) base)
    (hprincipalTrace : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ ball base outerRadius, point normal = 0 →
        principal point (spatialDirection column) row = 0)
    (hforcingTrace : ∀ point ∈ ball base outerRadius, point normal = 0 → forcing point normal = 0) :
    ∃ radius > (0 : ℝ), radius < outerRadius ∧ ∃ principalLip forcingLip : ℝ≥0,
      LipschitzOnWith principalLip
        (fun point => Elliptic.matrixCLM (reflectedMatrix normal
          (fun other row column => principal other (spatialDirection column) row) point))
        (closedBall base radius) ∧
      LipschitzOnWith forcingLip
        (fun point => WithLp.toLp 2 (fun row => gradientExtension normal
          (fun row other => forcing other row) row point)) (closedBall base radius) := by
  have hconvex : Convex ℝ (closedUpperHalfSpace normal) :=
    (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) normal).toLinearMap
  obtain ⟨principalBound, principalRegion, hprincipalRegion, hprincipalLip⟩ :=
    hprincipal.exists_lipschitzOnWith hconvex
  obtain ⟨forcingBound, forcingRegion, hforcingRegion, hforcingLip⟩ :=
    hforcing.exists_lipschitzOnWith hconvex
  obtain ⟨principalRadius, hprincipalRadius, hprincipalSubset⟩ :=
    Metric.mem_nhdsWithin_iff.mp hprincipalRegion
  obtain ⟨forcingRadius, hforcingRadius, hforcingSubset⟩ :=
    Metric.mem_nhdsWithin_iff.mp hforcingRegion
  let radius := min (outerRadius / 2) (min (principalRadius / 2) (forcingRadius / 2))
  have hradius : 0 < radius := lt_min (half_pos houter)
    (lt_min (half_pos hprincipalRadius) (half_pos hforcingRadius))
  have hsmall : radius < outerRadius := (min_le_left _ _).trans_lt (half_lt_self houter)
  have hprincipalSmall : radius < principalRadius :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hprincipalRadius)
  have hforcingSmall : radius < forcingRadius :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hforcingRadius)
  have hprincipalHolder : ∀ row column, HolderOnWith principalBound 1
      (fun point => principal point (spatialDirection column) row)
      (closedBall base radius ∩ closedUpperHalfSpace normal) := by
    intro row column
    apply holderOnWith_one.mpr
    apply LipschitzOnWith.of_dist_le_mul
    intro first hf last hl
    have hnorm : ‖principal first (spatialDirection column) - principal last (spatialDirection column)‖ ≤
        ‖principal first - principal last‖ := by
      simpa only [ContinuousLinearMap.sub_apply, spatialDirection, EuclideanSpace.single,
        PiLp.norm_single, norm_one, mul_one] using
        (principal first - principal last).le_opNorm (spatialDirection column)
    have hdistance : dist (principal first (spatialDirection column))
        (principal last (spatialDirection column)) ≤ dist (principal first) (principal last) := by
      simpa only [dist_eq_norm] using hnorm
    exact (PiLp.dist_apply_le _ _ row).trans (hdistance.trans
      (hprincipalLip.dist_le_mul first
        (hprincipalSubset ⟨closedBall_subset_ball hprincipalSmall hf.1, hf.2⟩) last
        (hprincipalSubset ⟨closedBall_subset_ball hprincipalSmall hl.1, hl.2⟩)))
  have hforcingHolder : ∀ row, HolderOnWith forcingBound 1 (fun point => forcing point row)
      (closedBall base radius ∩ closedUpperHalfSpace normal) := by
    intro row
    apply holderOnWith_one.mpr
    apply LipschitzOnWith.of_dist_le_mul
    intro first hf last hl
    exact (PiLp.dist_apply_le _ _ row).trans (hforcingLip.dist_le_mul first
      (hforcingSubset ⟨closedBall_subset_ball hforcingSmall hf.1, hf.2⟩) last
      (hforcingSubset ⟨closedBall_subset_ball hforcingSmall hl.1, hl.2⟩))
  refine ⟨radius, hradius, hsmall, 6 * principalBound, 6 * forcingBound, ?_, ?_⟩
  · apply holderOnWith_one.mp
    apply reflectedMatrix_operator_holderOn_closedBall normal base hbase radius
      (fun point row column => principal point (spatialDirection column) row) hprincipalHolder
    intro row column hmixed point hp hz
    exact hprincipalTrace row column hmixed point (closedBall_subset_ball hsmall hp) hz
  · apply holderOnWith_one.mp
    apply gradientExtension_vector_holderOn_closedBall normal base hbase radius forcing hforcingHolder
    intro point hp hz
    exact hforcingTrace point (closedBall_subset_ball hsmall hp) hz

end

end JSPPenrose.NeumannReflection
