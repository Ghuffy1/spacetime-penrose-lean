import JSPPenrose.DirichletSourceDivergence
import JSPPenrose.MatrixGradientFlux
import JSPPenrose.NonlinearLocalC1

/-! Remove the coordinate divergence drift of the frozen equation on a
compactly contained ball. This retains the unweighted coordinate density. -/
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology NNReal ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

def interiorDriftDivergence (source : SpatialPoint → SpatialPoint) (p : SpatialPoint) : ℝ :=
  ∑ row : SpatialIndex, partialD row (fun x => source x row) p

theorem frozen_coordinate_drift_integration (base : SpatialPoint) (radius : ℝ)
    (source : SpatialPoint → SpatialPoint)
    (hs : ∀ p ∈ closedBall base radius, ContDiffAt ℝ 1 source p) :
    ContinuousOn (interiorDriftDivergence source) (closedBall base radius) ∧
    ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
      (∫ p in ball base radius, inner ℝ (source p) (gradient test p)) =
        -(∫ p in ball base radius, interiorDriftDivergence source p * test p) := by
  let upper := ball base radius
  let compact := closedBall base radius
  have hupper : IsOpen upper := isOpen_ball
  have hcompact : IsCompact compact := isCompact_closedBall base radius
  have hsubset : upper ⊆ compact := ball_subset_closedBall
  have hentry (row : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 1 (fun other => source other row) point :=
    (EuclideanSpace.proj (𝕜 := ℝ) row).contDiff.contDiffAt.comp point (hs point hp)
  have hentryOn (row : SpatialIndex) : ContDiffOn ℝ 1 (fun point => source point row) upper :=
    fun point hp => (hentry row point (hsubset hp)).contDiffWithinAt
  have hentryContinuous (row : SpatialIndex) : ContinuousOn (fun point => source point row) compact :=
    fun point hp => (hentry row point hp).continuousAt.continuousWithinAt
  have hpartialContinuous (row : SpatialIndex) :
      ContinuousOn (partialD row (fun other => source other row)) compact := by
    intro point hp
    exact (((hentry row point hp).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  constructor
  · exact continuousOn_finsetSum Finset.univ (fun row _ => hpartialContinuous row)
  have hentryMem (row : SpatialIndex) :
      MemLp (fun point => source point row) 2 (volume.restrict upper) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hupper.measurableSet hcompact hsubset
      (hentryContinuous row) 2
  have hpartialMem (row : SpatialIndex) :
      MemLp (partialD row (fun other => source other row)) 2 (volume.restrict upper) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hupper.measurableSet hcompact hsubset
      (hpartialContinuous row) 2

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
        (fun hm => hp (htest.tsupport_subset hm)), ContinuousLinearMap.zero_apply]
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

end
end JSPPenrose.NonlinearEvans
