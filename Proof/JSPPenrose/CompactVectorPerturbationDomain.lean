module

public import JSPPenrose.CompactVectorPerturbation

/-!
A compactly supported coordinate vector perturbation preserves its open
chart target for a common small time interval. Compactness also provides
one uniform displacement bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactVectorPerturbation

noncomputable section

open Filter Set
open scoped Topology ContDiff

theorem exists_target_preserving_interval {vector : SpatialPoint → SpatialPoint}
    (hsupport : HasCompactSupport vector) (hsmooth : ContDiff ℝ ∞ vector)
    (target : Set SpatialPoint) (htarget : IsOpen target) (hsupportTarget : tsupport vector ⊆ target) :
    ∃ radius > (0 : ℝ), ∀ parameter : ℝ, |parameter| < radius →
      MapsTo (map vector parameter) target target := by
  let good : Set (ℝ × SpatialPoint) :=
    {pair | map vector pair.1 pair.2 ∈ target}
  have hgood : IsOpen good := htarget.preimage (joint_contDiff hsmooth).continuous
  have hzero : ({0} : Set ℝ) ×ˢ tsupport vector ⊆ good := by
    rintro ⟨parameter, point⟩ ⟨hparameter, hpoint⟩
    have hparameterZero : parameter = 0 := hparameter
    subst parameter
    change map vector 0 point ∈ target
    rw [map_zero]
    exact hsupportTarget hpoint
  obtain ⟨interval, neighborhood, hinterval, _hneighborhood,
      hzeroInterval, hsupportNeighborhood, hproduct⟩ :=
    generalized_tube_lemma isCompact_singleton hsupport hgood hzero
  have hzeroMem : (0 : ℝ) ∈ interval := hzeroInterval (mem_singleton 0)
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp (hinterval.mem_nhds hzeroMem)
  refine ⟨radius, hradius, ?_⟩
  intro parameter hparameter point hpoint
  by_cases hsupportPoint : point ∈ tsupport vector
  · have hpair : (parameter, point) ∈ interval ×ˢ neighborhood := by
      exact ⟨hball (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hparameter),
        hsupportNeighborhood hsupportPoint⟩
    exact hproduct hpair
  · rwa [map_eq_self_off vector parameter hsupportPoint]

theorem exists_regular_target_interval {vector : SpatialPoint → SpatialPoint}
    (hsupport : HasCompactSupport vector) (hsmooth : ContDiff ℝ ∞ vector)
    (target : Set SpatialPoint) (htarget : IsOpen target) (hsupportTarget : tsupport vector ⊆ target) :
    ∃ radius > (0 : ℝ), ∀ parameter : ℝ, |parameter| < radius →
      IsHomeomorph (map vector parameter) ∧
      (∀ point, (fderiv ℝ (map vector parameter) point).IsInvertible) ∧
      MapsTo (map vector parameter) target target := by
  obtain ⟨firstRadius, hfirstRadius, hregular⟩ := exists_regular_interval hsupport hsmooth
  obtain ⟨secondRadius, hsecondRadius, htargetMap⟩ :=
    exists_target_preserving_interval hsupport hsmooth target htarget hsupportTarget
  refine ⟨min firstRadius secondRadius, lt_min hfirstRadius hsecondRadius, ?_⟩
  intro parameter hparameter
  have hfirst := hregular parameter (hparameter.trans_le (min_le_left _ _))
  exact ⟨hfirst.1, hfirst.2,
    htargetMap parameter (hparameter.trans_le (min_le_right _ _))⟩

end

end JSPPenrose.CompactVectorPerturbation
