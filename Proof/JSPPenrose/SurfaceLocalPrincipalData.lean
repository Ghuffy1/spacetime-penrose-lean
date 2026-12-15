import JSPPenrose.SurfaceLocalHolder
import JSPPenrose.SurfaceLocalWeakPDE

/-!
The local Holder estimate applies uniformly to every actual surface
principal variational solution. The chart, cutoff and constants are
chosen before the solution and its L2 source.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceLocalPrincipalDataInstance0 : MeasurableSpace M := borel M
local instance surfaceLocalPrincipalDataInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceLocalPrincipalDataInstance2 : MeasurableSpace S := borel S
local instance surfaceLocalPrincipalDataInstance3 : BorelSpace S := ⟨rfl⟩

theorem H1.exists_local_principal_holder_data (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) :
    let base := (extChartAt (𝓡 2) center) center
    ∃ (radius : ℝ) (_ : 0 < radius) (constant : ℝ) (_ : 0 ≤ constant) (holder : ℝ≥0),
      closedBall base radius ⊆ (extChartAt (𝓡 2) center).target ∧
      ∀ (function : H1 surface data) (source : Lp ℝ 2 (surface.inducedAreaMeasure data)),
        (∀ test : H1 surface data, H1.dirichletForm surface data function test =
          inner ℝ source (H1.valueMap surface data test)) →
        ∃ representative : SurfacePoint → ℝ,
          representative =ᵐ[volume.restrict (ball base radius)]
            (H1.valueMap surface data function : S → ℝ) ∘ (extChartAt (𝓡 2) center).symm ∧
          HolderOnWith (holder * (‖function‖₊ + ‖source‖₊)) (1 / 2 : ℝ≥0)
            representative (closedBall base radius) ∧
          ∀ point ∈ closedBall base radius,
            ‖representative point‖ ≤ constant * (‖function‖ + ‖source‖) := by
  classical
  dsimp only
  let base := (extChartAt (𝓡 2) center) center
  have hbase : base ∈ (extChartAt (𝓡 2) center).target :=
    (extChartAt (𝓡 2) center).map_source (mem_extChartAt_source center)
  obtain ⟨outer, houter, houterBall⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target center).mem_nhds hbase)
  let radius := outer / 8
  have hradius : 0 < radius := div_pos houter (by norm_num)
  have hwide : closedBall base (4 * radius) ⊆ (extChartAt (𝓡 2) center).target := by
    apply subset_trans (closedBall_subset_ball ?_) houterBall
    dsimp [radius]
    linarith
  have htarget : closedBall base (2 * radius) ⊆ (extChartAt (𝓡 2) center).target :=
    (closedBall_subset_closedBall (by linarith)).trans hwide
  obtain ⟨cutoff, hcutoffSource, hcutoff, _⟩ := EmbeddedSurface.exists_surfaceChart_cutoff center base
    (2 * radius) (4 * radius) (by linarith) (by linarith) hwide
  obtain ⟨measureBound, hmeasureBound, hmeasure⟩ := surface.exists_surfaceChartInverse_domination data
    center (closedBall base (2 * radius)) (isCompact_closedBall _ _)
    ⟨base, mem_closedBall_self (by linarith)⟩ htarget
  have hdomination : Measure.map (EmbeddedSurface.surfaceChartInverse center)
      (volume.restrict (ball base (2 * radius))) ≤ measureBound • surface.inducedAreaMeasure data :=
    (Measure.map_mono (Measure.restrict_mono_set volume ball_subset_closedBall)
      (EmbeddedSurface.surfaceChartInverse_measurable center)).trans hmeasure
  let valueMap := H1.localValue surface data center cutoff hcutoffSource
  let derivativeMap := fun i => H1.localPartial surface data center cutoff hcutoffSource i
  let pullback := ChartLpTransfer.pullback (EmbeddedSurface.surfaceChartInverse center)
    (EmbeddedSurface.surfaceChartInverse_measurable center) measureBound hmeasureBound hdomination
  have hdensity : ContinuousOn (surface.chartAreaDensity data center) (closedBall base (2 * radius)) :=
    fun _ hpoint => (surface.chartAreaDensity_contDiffAt data center
      (htarget hpoint)).continuousAt.continuousWithinAt
  obtain ⟨densityBound, hdensityBound⟩ :=
    (isCompact_closedBall base (2 * radius)).exists_bound_of_continuousOn hdensity
  let densityConstant := max 0 densityBound
  have hdensityConstant : 0 ≤ densityConstant := le_max_left _ _
  let bound : ℝ := 1 + ‖valueMap‖ + (∑ i, ‖derivativeMap i‖) + densityConstant * ‖pullback‖
  have hboundNonneg : 0 ≤ bound := by dsimp [bound]; positivity
  let boundNN : ℝ≥0 := ⟨bound, hboundNonneg⟩
  obtain ⟨constant, hconstant, holder, hestimate⟩ := surface.exists_surface_local_holder_estimate data
    center base hradius (show radius < 2 * radius by linarith) htarget
  refine ⟨radius, hradius, constant * bound, mul_nonneg hconstant hboundNonneg,
    holder * boundNN, (closedBall_subset_closedBall (by linarith)).trans htarget, ?_⟩
  intro function source hequation
  let localSource := fun point => surface.chartAreaDensity data center point *
    source ((extChartAt (𝓡 2) center).symm point)
  have hlocalSource := H1.principal_source_memLp surface data center base (2 * radius) htarget
    measureBound hmeasureBound hdomination source
  have hsourceNorm : ‖hlocalSource.toLp localSource‖ ≤ densityConstant * ‖pullback‖ * ‖source‖ := by
    have hpullback := ChartLpTransfer.pullback_ae_eq (EmbeddedSurface.surfaceChartInverse center)
      (EmbeddedSurface.surfaceChartInverse_measurable center) measureBound hmeasureBound hdomination source
    have hpointwise : ∀ᵐ point ∂volume.restrict (ball base (2 * radius)),
        ‖hlocalSource.toLp localSource point‖ ≤ densityConstant * ‖pullback source point‖ := by
      filter_upwards [hlocalSource.coeFn_toLp, hpullback, ae_restrict_mem isOpen_ball.measurableSet]
        with point hsourcePoint hpullbackPoint hpoint
      rw [hsourcePoint, hpullbackPoint, EmbeddedSurface.surfaceChartInverse_of_mem_target center
        (htarget (ball_subset_closedBall hpoint))]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hdensityBound point (ball_subset_closedBall hpoint)).trans (le_max_right _ _)) (norm_nonneg _)
    simpa only [mul_assoc] using (Lp.norm_le_mul_norm_of_ae_le_mul hpointwise).trans
      (mul_le_mul_of_nonneg_left (pullback.le_opNorm source) hdensityConstant)
  let totalBound : ℝ≥0 := boundNN * (‖function‖₊ + ‖source‖₊)
  have hsumNonneg : 0 ≤ ∑ i, ‖derivativeMap i‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg (derivativeMap i))
  have hvalueBound : ‖valueMap function‖ ≤ totalBound := by
    have hmap : ‖valueMap‖ ≤ bound := by
      dsimp [bound]
      nlinarith [mul_nonneg hdensityConstant (norm_nonneg pullback)]
    have hnorm := valueMap.le_opNorm function
    change ‖valueMap function‖ ≤ bound * (‖function‖ + ‖source‖)
    nlinarith [norm_nonneg source, norm_nonneg function]
  have hderivativeBound (i : Fin 2) : ‖derivativeMap i function‖ ≤ totalBound := by
    have hsingle := Finset.single_le_sum (f := fun j : Fin 2 => ‖derivativeMap j‖)
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) => norm_nonneg (derivativeMap j))
      (Finset.mem_univ i)
    have hmap : ‖derivativeMap i‖ ≤ bound := by
      dsimp [bound]
      nlinarith [norm_nonneg valueMap, mul_nonneg hdensityConstant (norm_nonneg pullback)]
    have hnorm := (derivativeMap i).le_opNorm function
    change ‖derivativeMap i function‖ ≤ bound * (‖function‖ + ‖source‖)
    nlinarith [norm_nonneg source, norm_nonneg function]
  have hsourceBound : ‖hlocalSource.toLp localSource‖ ≤ totalBound := by
    have hterm : densityConstant * ‖pullback‖ ≤ bound := by
      dsimp [bound]
      linarith [norm_nonneg valueMap]
    change ‖hlocalSource.toLp localSource‖ ≤ bound * (‖function‖ + ‖source‖)
    nlinarith [norm_nonneg source, norm_nonneg function]
  have hweak : HasWeakGradOn (ball base (2 * radius)) (valueMap function)
      (fun i => derivativeMap i function) :=
    (localGraphValue_hasWeakGrad center cutoff hcutoffSource
      (H1.localGraph surface data center cutoff hcutoffSource function)).mono (subset_univ _)
  have hcutoffBall : ∀ point ∈ ball base (2 * radius),
      cutoff.val ((extChartAt (𝓡 2) center).symm point) = 1 :=
    fun point hpoint => hcutoff point (ball_subset_closedBall hpoint)
  have hsolution := H1.localWeakSol_of_principal_equation surface data center cutoff hcutoffSource
    base (2 * radius) htarget hcutoffBall source function hequation
  obtain ⟨representative, hae, hholder, hsup⟩ := hestimate (valueMap function)
    (fun i => derivativeMap i function) hweak localSource hlocalSource hsolution
    totalBound hvalueBound hderivativeBound hsourceBound
  have hpullback := H1.localValue_eq_intrinsic_pullback surface data center cutoff hcutoffSource
    base (2 * radius) (ball_subset_closedBall.trans htarget) hcutoffBall
    measureBound hmeasureBound hdomination function
  refine ⟨representative, Filter.EventuallyEq.trans hae
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hpullback), ?_, ?_⟩
  · simpa only [totalBound, mul_assoc] using hholder
  · intro point hpoint
    simpa only [totalBound, boundNN, NNReal.coe_mul, NNReal.coe_add, Lp.coe_nnNorm, mul_assoc]
      using! hsup point hpoint

end

end JSPPenrose.SurfaceEnergy
