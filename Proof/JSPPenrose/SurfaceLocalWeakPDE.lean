import JSPPenrose.SurfaceLocalTestForm
import JSPPenrose.SurfaceDriftForm

/-!
The genuine surface variational equation becomes a two-dimensional
local weak equation, with the actual density-weighted principal matrix.
Local H1 values agree with the same intrinsic value-map representative.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise ENNReal NNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceLocalWeakPDEInstance0 : MeasurableSpace M := borel M
local instance surfaceLocalWeakPDEInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceLocalWeakPDEInstance2 : MeasurableSpace S := borel S
local instance surfaceLocalWeakPDEInstance3 : BorelSpace S := ⟨rfl⟩

theorem H1.localValue_eq_intrinsic_pullback (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (base : SurfacePoint) (radius : ℝ)
    (htarget : ball base radius ⊆ (extChartAt (𝓡 2) center).target)
    (hcutoff : ∀ coordinate ∈ ball base radius,
      cutoff.val ((extChartAt (𝓡 2) center).symm coordinate) = 1)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map (EmbeddedSurface.surfaceChartInverse center)
      (volume.restrict (ball base radius)) ≤ bound • surface.inducedAreaMeasure data)
    (function : H1 surface data) :
    (H1.localValue surface data center cutoff hsource function : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (H1.valueMap surface data function : S → ℝ) ∘ (extChartAt (𝓡 2) center).symm := by
  let pullback := ChartLpTransfer.pullback (EmbeddedSurface.surfaceChartInverse center)
    (EmbeddedSurface.surfaceChartInverse_measurable center) bound hbound hdomination
  let localValue := (restrictL2 (Ω := ball base radius)).comp
    (H1.localValue surface data center cutoff hsource)
  have hquasi : QuasiMeasurePreserving (EmbeddedSurface.surfaceChartInverse center)
      (volume.restrict (ball base radius)) (surface.inducedAreaMeasure data) :=
    ⟨(EmbeddedSurface.surfaceChartInverse_measurable center).aemeasurable,
      Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hequal (value : H1 surface data) : localValue value = pullback (H1.valueMap surface data value) := by
    refine UniformSpace.Completion.induction_on value
      (isClosed_eq localValue.continuous (pullback.continuous.comp (H1.valueMap surface data).continuous)) ?_
    intro generator
    apply Lp.ext
    have hlocal := ae_restrict_of_ae (s:=ball base radius)
      (H1.localValue_coe_ae surface data center cutoff hsource generator)
    have hglobal := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae surface data generator)
    have hpullback := ChartLpTransfer.pullback_ae_eq (EmbeddedSurface.surfaceChartInverse center)
      (EmbeddedSurface.surfaceChartInverse_measurable center) bound hbound hdomination
      (EnergyGenerator.valueLp surface data generator)
    rw [H1.valueMap_coe]
    filter_upwards [coeFn_restrictL2 (Ω := ball base radius)
        (H1.localValue surface data center cutoff hsource generator), hlocal, hglobal, hpullback,
        ae_restrict_mem isOpen_ball.measurableSet]
      with coordinate hrestriction hlocalPoint hglobalPoint hpullbackPoint hcoordinate
    change restrictL2 (H1.localValue surface data center cutoff hsource generator) coordinate = _
    erw [hrestriction, hlocalPoint, hpullbackPoint]
    rw [localCoordinateFunction_eq_on_ball center cutoff (EnergyGenerator.toSmooth surface data generator)
      base radius htarget hcutoff hcoordinate]
    change _ = EnergyGenerator.valueLp surface data generator
      (EmbeddedSurface.surfaceChartInverse center coordinate)
    simp only [Function.comp_apply] at hglobalPoint
    rw [hglobalPoint, EmbeddedSurface.surfaceChartInverse_of_mem_target center (htarget hcoordinate)]
    rfl
  have hpullback := ChartLpTransfer.pullback_ae_eq (EmbeddedSurface.surfaceChartInverse center)
    (EmbeddedSurface.surfaceChartInverse_measurable center) bound hbound hdomination
    (H1.valueMap surface data function)
  have hrestriction := coeFn_restrictL2 (Ω := ball base radius)
    (H1.localValue surface data center cutoff hsource function)
  have hclasses : (localValue function : SurfacePoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
      (pullback (H1.valueMap surface data function) : SurfacePoint → ℝ) := by rw [hequal function]
  filter_upwards [hrestriction, hclasses, hpullback, ae_restrict_mem isOpen_ball.measurableSet]
    with coordinate hrestrictionPoint hclassPoint hpullbackPoint hcoordinate
  change _ = H1.valueMap surface data function ((extChartAt (𝓡 2) center).symm coordinate)
  erw [← hrestrictionPoint, hclassPoint, hpullbackPoint,
    EmbeddedSurface.surfaceChartInverse_of_mem_target center (htarget hcoordinate)]

theorem source_inner_surfaceTest (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (base : SurfacePoint) (radius : ℝ)
    (htarget : ball base radius ⊆ (extChartAt (𝓡 2) center).target)
    (test : SurfacePoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test) (htestBall : tsupport test ⊆ ball base radius) :
    inner ℝ source (H1.valueMap surface data
        ((show EnergyGenerator surface data from EmbeddedSurface.surfaceTestGenerator center test htest
          hcompact (htestBall.trans htarget)) : H1 surface data)) =
      ∫ coordinate in ball base radius, surface.chartAreaDensity data center coordinate *
        source ((extChartAt (𝓡 2) center).symm coordinate) * test coordinate := by
  rw [H1.valueMap_coe, L2.inner_def]
  calc
    _ = ∫ point, source point * EmbeddedSurface.surfaceTestLift center test point
        ∂surface.inducedAreaMeasure data := by
      apply integral_congr_ae
      filter_upwards [EnergyGenerator.valueLp_ae surface data
        (show EnergyGenerator surface data from EmbeddedSurface.surfaceTestGenerator center test htest
          hcompact (htestBall.trans htarget))] with point hpoint
      rw [hpoint, Real.inner_apply]
      rfl
    _ = ∫ coordinate in (extChartAt (𝓡 2) center).target,
        surface.chartAreaDensity data center coordinate *
          source ((extChartAt (𝓡 2) center).symm coordinate) * test coordinate :=
      surface.integral_surfaceTestLift data center source test htest.continuous
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (isOpen_extChartAt_target center).measurableSet htarget
      intro coordinate hcoordinate
      have hzero : test coordinate = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hcoordinate.2 (htestBall h))
      rw [hzero, mul_zero]

theorem H1.localWeakSol_of_principal_equation (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (base : SurfacePoint) (radius : ℝ)
    (htarget : closedBall base radius ⊆ (extChartAt (𝓡 2) center).target)
    (hcutoff : ∀ coordinate ∈ ball base radius,
      cutoff.val ((extChartAt (𝓡 2) center).symm coordinate) = 1)
    (source : Lp ℝ 2 (surface.inducedAreaMeasure data)) (function : H1 surface data)
    (hequation : ∀ test : H1 surface data,
      H1.dirichletForm surface data function test = inner ℝ source (H1.valueMap surface data test)) :
    LocalWeakSol (ball base radius)
      (SurfaceCalculus.weightedInverseMetric (surface.surfaceChartMetric data center))
      (fun _ _ => 0) (fun _ => 0)
      (fun coordinate => surface.chartAreaDensity data center coordinate *
        source ((extChartAt (𝓡 2) center).symm coordinate))
      (H1.localValue surface data center cutoff hsource function)
      (fun i => H1.localPartial surface data center cutoff hsource i function) := by
  intro test htest hcompact htestBall
  let testGenerator : EnergyGenerator surface data :=
    EmbeddedSurface.surfaceTestGenerator center test htest hcompact
      (htestBall.trans (ball_subset_closedBall.trans htarget))
  have hform := H1.dirichletForm_surfaceTest surface data center cutoff hsource base radius
    htarget hcutoff test htest hcompact htestBall function
  have hright := source_inner_surfaceTest surface data center source base radius
    (ball_subset_closedBall.trans htarget) test htest hcompact htestBall
  have hidentity := hform.symm.trans ((hequation testGenerator).trans hright)
  simpa only [zero_mul, mul_zero, integral_zero, Finset.sum_const_zero, add_zero] using hidentity

omit [T2Space M] [CompactSpace S] in
theorem H1.principal_source_memLp (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (base : SurfacePoint) (radius : ℝ)
    (htarget : closedBall base radius ⊆ (extChartAt (𝓡 2) center).target)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map (EmbeddedSurface.surfaceChartInverse center)
      (volume.restrict (ball base radius)) ≤ bound • surface.inducedAreaMeasure data)
    (source : Lp ℝ 2 (surface.inducedAreaMeasure data)) :
    MemLp (fun coordinate => surface.chartAreaDensity data center coordinate *
      source ((extChartAt (𝓡 2) center).symm coordinate)) 2 (volume.restrict (ball base radius)) := by
  let pullback := ChartLpTransfer.pullback (EmbeddedSurface.surfaceChartInverse center)
    (EmbeddedSurface.surfaceChartInverse_measurable center) bound hbound hdomination source
  have hpullback : (pullback : SurfacePoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
      fun coordinate => source ((extChartAt (𝓡 2) center).symm coordinate) := by
    filter_upwards [ChartLpTransfer.pullback_ae_eq (EmbeddedSurface.surfaceChartInverse center)
      (EmbeddedSurface.surfaceChartInverse_measurable center) bound hbound hdomination source,
      ae_restrict_mem isOpen_ball.measurableSet] with coordinate hpoint hcoordinate
    rw [hpoint, EmbeddedSurface.surfaceChartInverse_of_mem_target center
      (htarget (ball_subset_closedBall hcoordinate))]
  have hdensity : MemLp (surface.chartAreaDensity data center) ⊤
      (volume.restrict (ball base radius)) :=
    surface_memLp_of_continuousOn_compact isOpen_ball.measurableSet
      (isCompact_closedBall base radius) ball_subset_closedBall
      (fun _ hpoint => (surface.chartAreaDensity_contDiffAt data center
        (htarget hpoint)).continuousAt.continuousWithinAt) ⊤
  exact hdensity.mul ((Lp.memLp pullback).ae_eq hpullback)

theorem H1.principal_equation_of_shifted_drift (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ) (hpotential : Continuous potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (function : H1 surface data)
    (hequation : ∀ test : H1 surface data,
      H1.shiftedDriftForm surface data potential hpotential field hfield shift function test =
        inner ℝ source (H1.valueMap surface data test)) :
    ∀ test : H1 surface data, H1.dirichletForm surface data function test =
      inner ℝ (source - (2 : ℝ) • H1.directionalMap surface data field hfield function -
        coefficientMap surface data (driftZerothCoefficient surface data potential field)
          (driftZerothCoefficient_continuous surface data potential hpotential field hfield)
          (H1.valueMap surface data function) - shift • H1.valueMap surface data function)
        (H1.valueMap surface data test) := by
  intro test
  have hidentity := hequation test
  rw [H1.shiftedDriftForm_apply, H1.driftForm_apply] at hidentity
  rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  linarith

end

end JSPPenrose.SurfaceEnergy
