import JSPPenrose.FrozenInteriorDivergence

/-! The interior divergence is square integrable up to the chart face for a vector field with a one-sided C¹ extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.NonlinearEvans
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open EllipticPdes.Embedding NeumannReflection ManifoldMixedGraph.ArtificialDirichlet

theorem upper_coordinate_drift_integration (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (source : SpatialPoint → SpatialPoint)
    (hsource : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 source (closedUpperHalfSpace normal) point) :
    MemLp (interiorDriftDivergence source) 2 (volume.restrict (openUpperHalfBall normal base radius)) ∧
    ∀ test : SpatialPoint → ℝ, IsTestFn (openUpperHalfBall normal base radius) test →
      (∫ p in openUpperHalfBall normal base radius, inner ℝ (source p) (gradient test p)) =
        -(∫ p in openUpperHalfBall normal base radius, interiorDriftDivergence source p * test p) := by
  let upper := openUpperHalfBall normal base radius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  have hupper : IsOpen upper := isOpen_openUpperHalfBall normal base radius
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)
  have hsubset : upper ⊆ compact := fun p hp => ⟨ball_subset_closedBall hp.1, show 0 ≤ p normal from (show 0 < p normal from hp.2).le⟩
  have hentry (row : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (fun other => source other row) (closedUpperHalfSpace normal) point :=
    (EuclideanSpace.proj (𝕜 := ℝ) row).contDiff.contDiffAt.comp_contDiffWithinAt point (hsource point hp)
  have hentryOn (row : SpatialIndex) : ContDiffOn ℝ 1 (fun point => source point row) upper :=
    fun point hp => (hentry row point (hsubset hp)).mono (fun y ho => show 0 ≤ y normal from (show 0 < y normal from ho.2).le)
  have hentryContinuous (row : SpatialIndex) : ContinuousOn (fun point => source point row) compact :=
    fun point hp => (hentry row point hp).continuousWithinAt.mono inter_subset_right
  have hpartialContinuous (row : SpatialIndex) :
      ContinuousOn (withinPartial normal row (fun other => source other row)) compact := by
    intro point hp
    exact (((hentry row point hp).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hp.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  have hentryMem (row : SpatialIndex) :
      MemLp (fun point => source point row) 2 (volume.restrict upper) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hupper.measurableSet hcompact hsubset
      (hentryContinuous row) 2
  have hpartialMem (row : SpatialIndex) :
      MemLp (partialD row (fun other => source other row)) 2 (volume.restrict upper) := by
    apply (WeakRegularizedSource.memLp_of_continuousOn_compact hupper.measurableSet hcompact hsubset
      (hpartialContinuous row) 2).ae_eq
    filter_upwards [ae_restrict_mem hupper.measurableSet] with x hx
    exact withinPartial_eq_partialDerivative normal row (fun other => source other row) hx.2
  refine ⟨memLp_finsetSum Finset.univ (fun row _ => hpartialMem row),?_⟩
  intro test htest
  have hparts (row : SpatialIndex) :
      (∫ point in upper, source point row * partialD row test point) =
        -(∫ point in upper, partialD row (fun other => source other row) point * test point) := by
    have hweak := EllipticPdes.hasWeakFDerivOn_fderiv (Ω := ⟨upper, hupper⟩) (μ := volume) (hentryOn row)
    have hidentity := (hweak (spatialDirection row)).integral_eq
      htest.contDiff htest.hasCompactSupport htest.tsupport_subset
    have hzeroTest (point : SpatialPoint) (hp : point ∉ upper) : test point = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hp (htest.tsupport_subset hm))
    have hzeroGradient (point : SpatialPoint) (hp : point ∉ upper) : partialD row test point = 0 := by
      simp only [partialD, fderiv_of_notMem_tsupport ℝ
        (fun hm => hp (htest.tsupport_subset hm)), zero_apply]
    have hleft : (∫ point, source point row * partialD row test point) =
        ∫ point in upper, source point row * partialD row test point :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun point hp => by rw [hzeroGradient point hp, mul_zero])).symm
    have hright : (∫ point, partialD row (fun other => source other row) point * test point) =
        ∫ point in upper, partialD row (fun other => source other row) point * test point :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun point hp => by rw [hzeroTest point hp, mul_zero])).symm
    have h : (∫ point, source point row * partialD row test point) =
        -(∫ point, partialD row (fun other => source other row) point * test point) := by
      simpa only [partialD, spatialDirection, smul_eq_mul, mul_comm] using hidentity
    rw [hleft, hright] at h
    exact h
  have hterm (row : SpatialIndex) : IntegrableOn
      (fun point => partialD row (fun other => source other row) point * test point)
      upper volume := (hpartialMem row).integrable_mul htest.memLp
  have hpair (row : SpatialIndex) : IntegrableOn
      (fun point => source point row * partialD row test point) upper volume :=
    (hentryMem row).integrable_mul (htest.memLp_partialD row)
  calc
    _ = ∫ point in upper, ∑ row : SpatialIndex, source point row * partialD row test point := by
      apply integral_congr_ae
      filter_upwards with point
      simp only [PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply, partialD_eq_partialDerivative]
    _ = ∑ row, ∫ point in upper, source point row * partialD row test point :=
      integral_finsetSum _ (fun row _ => hpair row)
    _ = -(∑ row, ∫ point in upper, partialD row (fun other => source other row) point * test point) := by
      simp_rw [hparts, Finset.sum_neg_distrib]
    _ = _ := by
      simp only [interiorDriftDivergence, Finset.sum_mul]
      rw [integral_finsetSum _ (fun row _ => hterm row)]


end JSPPenrose.NonlinearEvans
