import JSPPenrose.SurfaceLocalDrift
import JSPPenrose.SurfaceDriftC0

/-!
The actual surface drift variational equation gives the full smooth
coefficient coordinate weak equation, including transport and zeroth
terms on the left and the original source on the right.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace ENNReal NNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceFullWeakPDEInstance0 : MeasurableSpace M := borel M
local instance surfaceFullWeakPDEInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceFullWeakPDEInstance2 : MeasurableSpace S := borel S
local instance surfaceFullWeakPDEInstance3 : BorelSpace S := ⟨rfl⟩

def coordinateDriftCoefficient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (field : SurfaceVectorField S) (point : SurfacePoint) (index : Fin 2) : ℝ :=
  2 * surface.chartAreaDensity data center point *
    surface.surfaceDriftInCoordinates data center field point index

def coordinateZerothCoefficient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (potential : S → ℝ) (field : SurfaceVectorField S) (shift : ℝ)
    (point : SurfacePoint) : ℝ :=
  surface.chartAreaDensity data center point *
    (driftZerothCoefficient surface data potential field ((extChartAt (𝓡 2) center).symm point) + shift)

theorem H1.localWeakSol_of_shifted_drift (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (base : SurfacePoint) (radius : ℝ)
    (htarget : closedBall base radius ⊆ (extChartAt (𝓡 2) center).target)
    (hcutoff : ∀ coordinate ∈ ball base radius,
      cutoff.val ((extChartAt (𝓡 2) center).symm coordinate) = 1)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map (EmbeddedSurface.surfaceChartInverse center)
      (volume.restrict (ball base radius)) ≤ bound • surface.inducedAreaMeasure data)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (source : Lp ℝ 2 (surface.inducedAreaMeasure data)) (function : H1 surface data)
    (hequation : ∀ test : H1 surface data,
      H1.shiftedDriftForm surface data potential hpotential field hfield shift function test =
        inner ℝ source (H1.valueMap surface data test)) :
    LocalWeakSol (ball base radius)
      (SurfaceCalculus.weightedInverseMetric (surface.surfaceChartMetric data center))
      (coordinateDriftCoefficient surface data center field)
      (coordinateZerothCoefficient surface data center potential field shift)
      (fun coordinate => surface.chartAreaDensity data center coordinate *
        source ((extChartAt (𝓡 2) center).symm coordinate))
      (H1.localValue surface data center cutoff hsource function)
      (fun i => H1.localPartial surface data center cutoff hsource i function) := by
  let region := ball base radius
  let density := surface.chartAreaDensity data center
  let zeroth := driftZerothCoefficient surface data potential field
  let value := H1.valueMap surface data function
  let directional := H1.directionalMap surface data field hfield function
  let coefficientValue := coefficientMap surface data zeroth
    (driftZerothCoefficient_continuous surface data potential hpotential field hfield) value
  let principalSource := source - (2 : ℝ) • directional - coefficientValue - shift • value
  have hprincipal := H1.principal_equation_of_shifted_drift surface data potential hpotential
    field hfield shift source function hequation
  have hweak := H1.localWeakSol_of_principal_equation surface data center cutoff hsource
    base radius htarget hcutoff principalSource function hprincipal
  let pullback := ChartLpTransfer.pullback (EmbeddedSurface.surfaceChartInverse center)
    (EmbeddedSurface.surfaceChartInverse_measurable center) bound hbound hdomination
  have hquasi : QuasiMeasurePreserving (EmbeddedSurface.surfaceChartInverse center)
      (volume.restrict region) (surface.inducedAreaMeasure data) :=
    ⟨(EmbeddedSurface.surfaceChartInverse_measurable center).aemeasurable,
      Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hvalue := H1.localValue_eq_intrinsic_pullback surface data center cutoff hsource base radius
    (ball_subset_closedBall.trans htarget) hcutoff bound hbound hdomination function
  have hdirectional := H1.directionalMap_coordinate_formula surface data center cutoff hsource base radius
    htarget hcutoff bound hbound hdomination field hfield function
  have hcoefficient := hquasi.ae_eq_comp (coefficientProduct_ae surface data zeroth
    (driftZerothCoefficient_continuous surface data potential hpotential field hfield) value)
  have hsourceFormula : (fun coordinate => principalSource ((extChartAt (𝓡 2) center).symm coordinate))
      =ᵐ[volume.restrict region] fun coordinate =>
        source ((extChartAt (𝓡 2) center).symm coordinate) -
          2 * (∑ i, surface.surfaceDriftInCoordinates data center field coordinate i *
            H1.localPartial surface data center cutoff hsource i function coordinate) -
          (zeroth ((extChartAt (𝓡 2) center).symm coordinate) + shift) *
            H1.localValue surface data center cutoff hsource function coordinate := by
    have hfirst := hquasi.ae_eq_comp (Lp.coeFn_sub source ((2 : ℝ) • directional))
    have hsecond := hquasi.ae_eq_comp (Lp.coeFn_sub (source - (2 : ℝ) • directional) coefficientValue)
    have hthird := hquasi.ae_eq_comp (Lp.coeFn_sub (source - (2 : ℝ) • directional - coefficientValue) (shift • value))
    have htwice := hquasi.ae_eq_comp (Lp.coeFn_smul (2 : ℝ) directional)
    have hshift := hquasi.ae_eq_comp (Lp.coeFn_smul shift value)
    filter_upwards [hfirst, hsecond, hthird, htwice, hshift, hcoefficient, hdirectional, hvalue,
      ae_restrict_mem isOpen_ball.measurableSet]
      with coordinate hfirstPoint hsecondPoint hthirdPoint htwicePoint hshiftPoint hcoefficientPoint
        hdirectionalPoint hvaluePoint hcoordinate
    simp only [Function.comp_apply, EmbeddedSurface.surfaceChartInverse_of_mem_target center
      (htarget (ball_subset_closedBall hcoordinate))] at hfirstPoint hsecondPoint hthirdPoint htwicePoint hshiftPoint hcoefficientPoint
    change coefficientValue ((extChartAt (𝓡 2) center).symm coordinate) =
      zeroth ((extChartAt (𝓡 2) center).symm coordinate) *
        value ((extChartAt (𝓡 2) center).symm coordinate) at hcoefficientPoint
    simp only [Pi.sub_apply] at hfirstPoint hsecondPoint hthirdPoint
    simp only [Pi.smul_apply, smul_eq_mul] at htwicePoint hshiftPoint
    simp only [Function.comp_apply] at hvaluePoint
    dsimp only [principalSource]
    rw [hthirdPoint, hsecondPoint, hfirstPoint, htwicePoint, hshiftPoint,
      hcoefficientPoint, hdirectionalPoint, ← hvaluePoint]
    ring
  have hdensity : MemLp density ⊤ (volume.restrict region) :=
    surface_memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall (fun _ hpoint => (surface.chartAreaDensity_contDiffAt data center
        (htarget hpoint)).continuousAt.continuousWithinAt) ⊤
  have hlocalValue : MemLp (H1.localValue surface data center cutoff hsource function : SurfacePoint → ℝ)
      2 (volume.restrict region) :=
    (Lp.memLp _).mono_measure Measure.restrict_le_self
  have hlocalPartial (i : Fin 2) : MemLp
      (H1.localPartial surface data center cutoff hsource i function : SurfacePoint → ℝ)
      2 (volume.restrict region) := (Lp.memLp _).mono_measure Measure.restrict_le_self
  have hdrift (i : Fin 2) : MemLp (fun coordinate =>
      surface.surfaceDriftInCoordinates data center field coordinate i) ⊤ (volume.restrict region) := by
    apply surface_memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall
    intro coordinate hcoordinate
    have htarget' : coordinate ∈ (chartAt SurfacePoint center).target := by
      have h := htarget hcoordinate
      rwa [EmbeddedSurface.surfaceChart_target_eq center] at h
    exact (((EuclideanSpace.proj i).contDiff.contDiffAt.comp coordinate
      (surface.surfaceDriftInCoordinates_contDiffAt data center field hfield htarget')).continuousAt.continuousWithinAt)
  have hzeroth : MemLp (fun coordinate => zeroth ((extChartAt (𝓡 2) center).symm coordinate) + shift)
      ⊤ (volume.restrict region) := by
    apply surface_memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall
    intro coordinate hcoordinate
    exact (((driftZerothCoefficient_continuous surface data potential hpotential field hfield).continuousAt.comp
      (continuousAt_extChartAt_symm'' (htarget hcoordinate))).add continuousAt_const).continuousWithinAt
  intro test htest hcompact htestRegion
  have htestMem : MemLp test 2 (volume.restrict region) :=
    (htest.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hcompact).restrict region
  have htransportIntegrable (i : Fin 2) : Integrable
      (fun coordinate => coordinateDriftCoefficient surface data center field coordinate i *
        H1.localPartial surface data center cutoff hsource i function coordinate * test coordinate)
      (volume.restrict region) := by
    have h := ((hdensity.mul (r:=⊤) (hdrift i)).mul (r:=2) (hlocalPartial i)).integrable_mul htestMem
    exact (h.const_mul 2).congr (Eventually.of_forall fun coordinate => by
      change 2 * ((density coordinate * _ * _) * test coordinate) = _
      unfold coordinateDriftCoefficient
      ring)
  have hzerothIntegrable : Integrable
      (fun coordinate => coordinateZerothCoefficient surface data center potential field shift coordinate *
        H1.localValue surface data center cutoff hsource function coordinate * test coordinate)
      (volume.restrict region) := by
    exact ((hdensity.mul (r:=⊤) hzeroth).mul (r:=2) hlocalValue).integrable_mul htestMem
  have hsourceIntegrable : Integrable (fun coordinate => density coordinate *
      source ((extChartAt (𝓡 2) center).symm coordinate) * test coordinate) (volume.restrict region) :=
    (H1.principal_source_memLp surface data center base radius htarget bound hbound hdomination source).integrable_mul htestMem
  have hsourceIntegral : (∫ coordinate in region, density coordinate *
      principalSource ((extChartAt (𝓡 2) center).symm coordinate) * test coordinate) =
      (∫ coordinate in region, density coordinate * source ((extChartAt (𝓡 2) center).symm coordinate) * test coordinate) -
        (∑ i, ∫ coordinate in region, coordinateDriftCoefficient surface data center field coordinate i *
          H1.localPartial surface data center cutoff hsource i function coordinate * test coordinate) -
        ∫ coordinate in region, coordinateZerothCoefficient surface data center potential field shift coordinate *
          H1.localValue surface data center cutoff hsource function coordinate * test coordinate := by
    calc
      _ = ∫ coordinate in region,
          (density coordinate * source ((extChartAt (𝓡 2) center).symm coordinate) * test coordinate -
            ∑ i, coordinateDriftCoefficient surface data center field coordinate i *
              H1.localPartial surface data center cutoff hsource i function coordinate * test coordinate) -
          coordinateZerothCoefficient surface data center potential field shift coordinate *
            H1.localValue surface data center cutoff hsource function coordinate * test coordinate := by
        apply integral_congr_ae
        filter_upwards [hsourceFormula] with coordinate hpoint
        have htransportSum :
            density coordinate * (2 * (∑ i,
              surface.surfaceDriftInCoordinates data center field coordinate i *
                H1.localPartial surface data center cutoff hsource i function coordinate)) * test coordinate =
              ∑ i, coordinateDriftCoefficient surface data center field coordinate i *
                H1.localPartial surface data center cutoff hsource i function coordinate * test coordinate := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [coordinateDriftCoefficient, density]
          ring
        rw [hpoint]
        calc
          _ = density coordinate * source ((extChartAt (𝓡 2) center).symm coordinate) * test coordinate -
              density coordinate * (2 * (∑ i,
                surface.surfaceDriftInCoordinates data center field coordinate i *
                  H1.localPartial surface data center cutoff hsource i function coordinate)) * test coordinate -
              density coordinate *
                (zeroth ((extChartAt (𝓡 2) center).symm coordinate) + shift) *
                  H1.localValue surface data center cutoff hsource function coordinate * test coordinate := by
            ring
          _ = _ := by
            rw [htransportSum]
            rfl
      _ = _ := by
        erw [integral_sub (hsourceIntegrable.sub (integrable_finsetSum _ (fun i _ => htransportIntegrable i)))
          hzerothIntegrable,
          integral_sub hsourceIntegrable (integrable_finsetSum _ (fun i _ => htransportIntegrable i)),
          integral_finsetSum Finset.univ (fun i _ => htransportIntegrable i)]
  have hbaseWeak := hweak test htest hcompact htestRegion
  simp only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero] at hbaseWeak
  rw [hsourceIntegral] at hbaseWeak
  linarith

end

end JSPPenrose.SurfaceEnergy
