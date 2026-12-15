module
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import JSPPenrose.DirichletSourceDivergence
public import JSPPenrose.OddAffineFlux

/-! A C1 upper vector field has a bounded scalar divergence after its
Dirichlet reflection, with the original weak integral identity. -/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NeumannReflection ViscousJangReflection

theorem oddVector_upper_indicator_eq_dirichlet_ae
    (normal : SpatialIndex) (radius : ℝ) (field : SpatialPoint → SpatialPoint) :
    oddVector normal ((ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal).indicator field)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
        CompactFlatHessian.dirichletReflectedVector normal field := by
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [ae_restrict_of_ae hnonzero, ae_restrict_mem isOpen_ball.measurableSet]
    with point hn hp
  rcases lt_or_gt_of_ne hn with hnegative | hpositive
  · have hreflect : reflection normal point ∈ ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal := by
      constructor
      · simpa only [mem_ball, dist_zero_right, (reflection normal).norm_map] using hp
      · change 0 < reflection normal point normal
        rw [reflection_apply_normal]
        exact neg_pos.mpr hnegative
    rw [oddVector, if_neg (not_le_of_gt hnegative), indicator_of_mem hreflect]
    ext row
    simp only [CompactFlatHessian.dirichletReflectedVector, PiLp.toLp_apply,
      signedExtension_of_neg normal _ _ hnegative, PiLp.neg_apply, reflection_apply, neg_mul]
  · rw [oddVector, if_pos hpositive.le, indicator_of_mem (show point ∈ ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal from ⟨hp,hpositive⟩)]
    ext row
    simp only [CompactFlatHessian.dirichletReflectedVector, PiLp.toLp_apply,
      signedExtension_of_nonneg normal _ _ hpositive.le]

theorem exists_bounded_dirichlet_source_divergence
    (normal : SpatialIndex) (radius : ℝ) (field : SpatialPoint → SpatialPoint)
    (hfield : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 field (closedUpperHalfSpace normal) point) :
    ∃ divergence : L2D (ball (0 : SpatialPoint) radius), ∃ bound ≥ (0 : ℝ),
      (∀ᵐ point ∂volume.restrict (ball (0 : SpatialPoint) radius), |divergence point| ≤ bound) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball (0 : SpatialPoint) radius) test →
        (∫ point in ball (0 : SpatialPoint) radius,
          inner ℝ (CompactFlatHessian.dirichletReflectedVector normal field point) (gradient test point)) =
          -(∫ point in ball (0 : SpatialPoint) radius, divergence point * test point) := by
  let compact := closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal
  have hcompact : IsCompact compact := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)
  have hcomponent (row : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (fun other => field other row) (closedUpperHalfSpace normal) point :=
    (EuclideanSpace.proj (𝕜 := ℝ) row).contDiff.contDiffAt.comp_contDiffWithinAt point (hfield point hp)
  have hpartial (row : SpatialIndex) :
      ContinuousOn (withinPartial normal row (fun other => field other row)) compact := by
    intro point hp
    exact (((hcomponent row point hp).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hp.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  have hdivergence : ContinuousOn (upperVectorDivergence normal field) compact :=
    continuousOn_finsetSum Finset.univ (fun row _ => hpartial row)
  obtain ⟨rawBound, hrawBound⟩ := hcompact.exists_bound_of_continuousOn hdivergence
  let bound := max rawBound 0
  have hbound : 0 ≤ bound := le_max_right _ _
  have hupperBound (point : SpatialPoint) (hp : point ∈ compact) :
      |upperVectorDivergence normal field point| ≤ bound := by
    simpa only [Real.norm_eq_abs] using (hrawBound point hp).trans (le_max_left _ _)
  have hsignedBound (point : SpatialPoint) (hp : point ∈ ball (0 : SpatialPoint) radius) :
      |signedExtension normal (-1) (upperVectorDivergence normal field) point| ≤ bound := by
    by_cases hn : 0 ≤ point normal
    · simpa only [signedExtension_of_nonneg normal (-1) _ hn] using
        hupperBound point ⟨ball_subset_closedBall hp, hn⟩
    · have hreflect : reflection normal point ∈ compact := by
        constructor
        · simpa only [mem_closedBall, dist_zero_right, (reflection normal).norm_map] using
            ball_subset_closedBall hp
        · change 0 ≤ reflection normal point normal
          rw [reflection_apply_normal]
          exact neg_nonneg.mpr (le_of_not_ge hn)
      simpa only [signedExtension_of_neg normal (-1) _ (lt_of_not_ge hn), neg_one_mul, abs_neg]
        using hupperBound (reflection normal point) hreflect
  obtain ⟨divergence, hvalue, hequation⟩ :=
    dirichlet_reflected_source_divergence normal 0 (by simp) radius field hfield
  refine ⟨divergence, bound, hbound, ?_, hequation⟩
  filter_upwards [hvalue, ae_restrict_mem isOpen_ball.measurableSet] with point hv hp
  rw [hv]
  exact hsignedBound point hp

end

end JSPPenrose.NonlinearEvans
