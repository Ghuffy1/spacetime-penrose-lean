module

public import JSPPenrose.SurfaceChartLocalization
public import JSPPenrose.SurfaceLocalGraph
public import EllipticPdes.Extension.Basic

/-!
The actual surface H1 Dirichlet form tested against a lifted Euclidean
test agrees with the local weak-gradient pairing. This follows by
continuity from the smooth generators of the same H1 completion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology BigOperators RealInnerProductSpace Matrix.Norms.Elementwise ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩

theorem surface_memLp_of_continuousOn_compact
    {region compact : Set SurfacePoint} (hregion : MeasurableSet region)
    (hcompact : IsCompact compact) (hsubset : region ⊆ compact)
    {function : SurfacePoint → ℝ} (hcontinuous : ContinuousOn function compact)
    (p : ℝ≥0∞) : MemLp function p (volume.restrict region) := by
  letI : IsFiniteMeasure (volume.restrict region) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  exact MemLp.of_bound ((hcontinuous.mono hsubset).aestronglyMeasurable hregion) bound
    ((ae_restrict_mem hregion).mono fun point hpoint => hbound point (hsubset hpoint))

def H1.localPartial (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) (index : Fin 2) :
    H1 surface data →L[ℝ] EucL2 2 :=
  (localGraphPartial center cutoff hsource index).comp
    (H1.localGraph surface data center cutoff hsource)

theorem H1.localPartial_coe_ae (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (index : Fin 2) (function : EnergyGenerator surface data) :
    (H1.localPartial surface data center cutoff hsource index function : SurfacePoint → ℝ)
      =ᵐ[volume] partialD index
        (localCoordinateFunction center cutoff (EnergyGenerator.toSmooth surface data function)) := by
  have hextended := coeFn_extendL2 MeasurableSet.univ
    (localGeneratorGraph center cutoff hsource (EnergyGenerator.toSmooth surface data function) index.succ)
  have hvalue := localGeneratorGraph_partial_ae center cutoff hsource
    (EnergyGenerator.toSmooth surface data function) index
  change (extendL2 MeasurableSet.univ
    (((H1.localGraph surface data center cutoff hsource function : localGraphClosure center cutoff hsource) :
      H1amb (univ : Set SurfacePoint)) index.succ) : SurfacePoint → ℝ) =ᵐ[volume] _
  rw [H1.localGraph_coe]
  exact Filter.EventuallyEq.trans (by simpa only [indicator_univ] using hextended)
    (by simpa only [Measure.restrict_univ] using hvalue)

theorem localCoordinateFunction_eq_on_ball (center : S) (cutoff function : smoothFunctions S)
    (base : SurfacePoint) (radius : ℝ)
    (htarget : ball base radius ⊆ (extChartAt (𝓡 2) center).target)
    (hcutoff : ∀ coordinate ∈ ball base radius,
      (cutoff : S → ℝ) ((extChartAt (𝓡 2) center).symm coordinate) = 1) :
    EqOn (localCoordinateFunction center cutoff function)
      ((function : S → ℝ) ∘ (extChartAt (𝓡 2) center).symm) (ball base radius) := by
  intro coordinate hcoordinate
  rw [localCoordinateFunction, EmbeddedSurface.surfaceCoordinateTest_eq_on_target center _
    (htarget hcoordinate)]
  change (cutoff : S → ℝ) ((extChartAt (𝓡 2) center).symm coordinate) *
    (function : S → ℝ) ((extChartAt (𝓡 2) center).symm coordinate) = _
  rw [hcutoff coordinate hcoordinate, one_mul]
  rfl

theorem H1.localPartial_coe_on_ball (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (base : SurfacePoint) (radius : ℝ)
    (htarget : ball base radius ⊆ (extChartAt (𝓡 2) center).target)
    (hcutoff : ∀ coordinate ∈ ball base radius,
      (cutoff : S → ℝ) ((extChartAt (𝓡 2) center).symm coordinate) = 1)
    (index : Fin 2) (function : EnergyGenerator surface data) :
    (H1.localPartial surface data center cutoff hsource index function : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        SurfaceCalculus.partialDerivative index
          ((EnergyGenerator.toSmooth surface data function : S → ℝ) ∘
            (extChartAt (𝓡 2) center).symm) := by
  have hlocal := localCoordinateFunction_eq_on_ball center cutoff
    (EnergyGenerator.toSmooth surface data function) base radius htarget hcutoff
  filter_upwards [ae_restrict_of_ae
    (H1.localPartial_coe_ae surface data center cutoff hsource index function),
    ae_restrict_mem isOpen_ball.measurableSet] with coordinate hpartial hcoordinate
  rw [hpartial]
  have hequal : localCoordinateFunction center cutoff (EnergyGenerator.toSmooth surface data function)
      =ᶠ[𝓝 coordinate]
        (EnergyGenerator.toSmooth surface data function : S → ℝ) ∘
          (extChartAt (𝓡 2) center).symm :=
    hlocal.eventuallyEq_of_mem (isOpen_ball.mem_nhds hcoordinate)
  change fderiv ℝ _ coordinate (SurfaceCalculus.direction index) = _
  rw [hequal.fderiv_eq]
  rfl

theorem H1.dirichletForm_surfaceTest (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (base : SurfacePoint) (radius : ℝ)
    (htarget : closedBall base radius ⊆ (extChartAt (𝓡 2) center).target)
    (hcutoff : ∀ coordinate ∈ ball base radius,
      (cutoff : S → ℝ) ((extChartAt (𝓡 2) center).symm coordinate) = 1)
    (test : SurfacePoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test) (htestBall : tsupport test ⊆ ball base radius)
    (function : H1 surface data) :
    H1.dirichletForm surface data function
        ((show EnergyGenerator surface data from
          EmbeddedSurface.surfaceTestGenerator center test htest hcompact
            (htestBall.trans (ball_subset_closedBall.trans htarget))) : H1 surface data) =
      ∑ i, ∑ j, ∫ coordinate in ball base radius,
        SurfaceCalculus.weightedInverseMetric (surface.surfaceChartMetric data center) coordinate i j *
          H1.localPartial surface data center cutoff hsource i function coordinate *
          partialD j test coordinate := by
  let region := ball base radius
  let compact := closedBall base radius
  let matrix := SurfaceCalculus.weightedInverseMetric (surface.surfaceChartMetric data center)
  let coefficient := fun i j coordinate => matrix coordinate i j * partialD j test coordinate
  have hcoefficient (i j : Fin 2) : MemLp (coefficient i j) 2 (volume.restrict region) := by
    apply surface_memLp_of_continuousOn_compact isOpen_ball.measurableSet
      (isCompact_closedBall base radius) ball_subset_closedBall
    intro coordinate hcoordinate
    have hcoordinateTarget : coordinate ∈ (extChartAt (𝓡 2) center).target := htarget hcoordinate
    have hcoordinateChart : coordinate ∈ (chartAt SurfacePoint center).target := by
      rwa [EmbeddedSurface.surfaceChart_target_eq center] at hcoordinateTarget
    have hmetric := surface.surfaceChartMetric_contDiffAt data center
      hcoordinateChart
    have hpositive := surface.surfaceChartMetric_posDef data center
      hcoordinateChart
    have hmatrix := SurfaceCalculus.weightedInverseMetric_contDiffAt hmetric hpositive.det_pos
    have hentry := (SurfaceCalculus.entryMap i j).contDiff.contDiffAt.comp coordinate hmatrix
    exact (hentry.continuousAt.mul
      (htest.continuous_partialD (by simp) j).continuousAt).continuousWithinAt
  let coefficientClass := fun i j => (hcoefficient i j).toLp (coefficient i j)
  let localDerivative := fun i => (restrictL2 (Ω := region)).comp
    (H1.localPartial surface data center cutoff hsource i)
  let coordinateForm := fun value : H1 surface data =>
    ∑ i, ∑ j, inner ℝ (localDerivative i value) (coefficientClass i j)
  have hcontinuous : Continuous coordinateForm := by
    exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => (localDerivative i).continuous.inner continuous_const))
  have hformula (value : H1 surface data) : coordinateForm value =
      ∑ i, ∑ j, ∫ coordinate in region,
        matrix coordinate i j * H1.localPartial surface data center cutoff hsource i value coordinate *
          partialD j test coordinate := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_restrictL2 (Ω := region)
      (H1.localPartial surface data center cutoff hsource i value),
      (hcoefficient i j).coeFn_toLp] with coordinate hpartial hweight
    change inner ℝ
      (restrictL2 (Ω := region)
        (H1.localPartial surface data center cutoff hsource i value) coordinate)
      ((hcoefficient i j).toLp (coefficient i j) coordinate) = _
    rw [hpartial, hweight, Real.inner_apply]
    change _ * (matrix coordinate i j * partialD j test coordinate) = _
    ring
  have hmain (value : H1 surface data) : H1.dirichletForm surface data value
      ((show EnergyGenerator surface data from
        EmbeddedSurface.surfaceTestGenerator center test htest hcompact
          (htestBall.trans (ball_subset_closedBall.trans htarget))) : H1 surface data) =
        coordinateForm value := by
    refine UniformSpace.Completion.induction_on value
      (isClosed_eq (by fun_prop) hcontinuous) ?_
    intro generator
    rw [surface.generator_dirichletForm_surfaceTest data center generator test htest hcompact
      (htestBall.trans (ball_subset_closedBall.trans htarget)), hformula]
    have hintegrable (i j : Fin 2) : Integrable
        (fun coordinate => matrix coordinate i j *
          SurfaceCalculus.partialDerivative i
            ((EnergyGenerator.toSmooth surface data generator : S → ℝ) ∘
              (extChartAt (𝓡 2) center).symm) coordinate * partialD j test coordinate)
        (volume.restrict region) := by
      have hpartial := H1.localPartial_coe_on_ball surface data center cutoff hsource
        base radius (ball_subset_closedBall.trans htarget) hcutoff i generator
      have hpartialMem : MemLp (fun coordinate => SurfaceCalculus.partialDerivative i
          ((EnergyGenerator.toSmooth surface data generator : S → ℝ) ∘
            (extChartAt (𝓡 2) center).symm) coordinate) 2 (volume.restrict region) :=
        ((Lp.memLp (H1.localPartial surface data center cutoff hsource i generator)).mono_measure
          Measure.restrict_le_self).ae_eq hpartial
      exact ((hcoefficient i j).integrable_mul hpartialMem).congr
        (Eventually.of_forall fun coordinate => by
          change (matrix coordinate i j * partialD j test coordinate) * _ = _
          ring)
    calc
      _ = ∫ coordinate in region, surface.chartAreaDensity data center coordinate *
          (∑ i, ∑ j, (surface.surfaceChartMetric data center coordinate)⁻¹ i j *
            SurfaceCalculus.partialDerivative i
              ((EnergyGenerator.toSmooth surface data generator : S → ℝ) ∘
                (extChartAt (𝓡 2) center).symm) coordinate *
              SurfaceCalculus.partialDerivative j test coordinate) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (isOpen_extChartAt_target center).measurableSet (ball_subset_closedBall.trans htarget)
        intro coordinate hcoordinate
        have hzero (j : Fin 2) : SurfaceCalculus.partialDerivative j test coordinate = 0 := by
          have houtside : coordinate ∉ tsupport test := fun h => hcoordinate.2 (htestBall h)
          unfold SurfaceCalculus.partialDerivative
          rw [fderiv_of_notMem_tsupport ℝ houtside]
          rfl
        simp only [hzero, mul_zero, Finset.sum_const_zero]
      _ = ∑ i, ∑ j, ∫ coordinate in region, matrix coordinate i j *
          SurfaceCalculus.partialDerivative i
            ((EnergyGenerator.toSmooth surface data generator : S → ℝ) ∘
              (extChartAt (𝓡 2) center).symm) coordinate * partialD j test coordinate := by
        calc
          _ = ∫ coordinate in region, ∑ i, ∑ j, matrix coordinate i j *
              SurfaceCalculus.partialDerivative i
                ((EnergyGenerator.toSmooth surface data generator : S → ℝ) ∘
                  (extChartAt (𝓡 2) center).symm) coordinate * partialD j test coordinate := by
            apply integral_congr_ae
            exact Eventually.of_forall fun coordinate => by
              simp only [Finset.mul_sum, matrix, SurfaceCalculus.weightedInverseMetric,
                Matrix.smul_apply, smul_eq_mul, surface.surfaceChartMetric_density data center]
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              simp only [partialD, SurfaceCalculus.partialDerivative,
                SurfaceCalculus.direction, mul_assoc]
          _ = _ := by
            rw [integral_finsetSum Finset.univ
              (fun i _ => integrable_finsetSum _ (fun j _ => hintegrable i j))]
            apply Finset.sum_congr rfl
            intro i _
            exact integral_finsetSum Finset.univ (fun j _ => hintegrable i j)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply integral_congr_ae
        filter_upwards [H1.localPartial_coe_on_ball surface data center cutoff hsource
          base radius (ball_subset_closedBall.trans htarget) hcutoff i generator]
          with coordinate hpartial
        rw [hpartial]
  exact (hmain function).trans (hformula function)

end

end JSPPenrose.SurfaceEnergy
