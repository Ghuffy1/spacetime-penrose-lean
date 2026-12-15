import JSPPenrose.SurfaceLocalWeakPDE
import JSPPenrose.SurfaceClassicalDriftCoordinates
import Mathlib.MeasureTheory.Function.Holder

/-!
The completed intrinsic directional derivative agrees in each genuine
surface chart with the coordinate drift acting on the weak gradient.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace ENNReal NNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

def localMultiplier {region : Set SurfacePoint} (coefficient : SurfacePoint → ℝ)
    (hcoefficient : MemLp coefficient ⊤ (volume.restrict region)) :
    L2D region →L[ℝ] L2D region :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).holderL (volume.restrict region) ⊤ 2 2
    (hcoefficient.toLp coefficient)

theorem localMultiplier_ae {region : Set SurfacePoint} (coefficient : SurfacePoint → ℝ)
    (hcoefficient : MemLp coefficient ⊤ (volume.restrict region)) (value : L2D region) :
    (localMultiplier coefficient hcoefficient value : SurfacePoint → ℝ)
      =ᵐ[volume.restrict region] fun point => coefficient point * value point := by
  change (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).holderL (volume.restrict region) ⊤ 2 2
    (hcoefficient.toLp coefficient) value =ᵐ[volume.restrict region] _
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).coeFn_holder
    (hcoefficient.toLp coefficient) value (r := 2), hcoefficient.coeFn_toLp]
    with point hproduct hcoefficientPoint
  rw [hproduct, hcoefficientPoint]
  rfl

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceLocalDriftInstance0 : MeasurableSpace M := borel M
local instance surfaceLocalDriftInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceLocalDriftInstance2 : MeasurableSpace S := borel S
local instance surfaceLocalDriftInstance3 : BorelSpace S := ⟨rfl⟩

theorem H1.directionalMap_coordinate_formula (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (base : SurfacePoint) (radius : ℝ)
    (htarget : closedBall base radius ⊆ (extChartAt (𝓡 2) center).target)
    (hcutoff : ∀ coordinate ∈ ball base radius,
      cutoff.val ((extChartAt (𝓡 2) center).symm coordinate) = 1)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map (EmbeddedSurface.surfaceChartInverse center)
      (volume.restrict (ball base radius)) ≤ bound • surface.inducedAreaMeasure data)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (function : H1 surface data) :
    (fun coordinate => H1.directionalMap surface data field hfield function
      ((extChartAt (𝓡 2) center).symm coordinate)) =ᵐ[volume.restrict (ball base radius)]
        fun coordinate => ∑ index,
          surface.surfaceDriftInCoordinates data center field coordinate index *
            H1.localPartial surface data center cutoff hsource index function coordinate := by
  let region := ball base radius
  let drift := surface.surfaceDriftInCoordinates data center field
  have hcoefficient (index : Fin 2) : MemLp (fun coordinate => drift coordinate index) ⊤
      (volume.restrict region) := by
    apply surface_memLp_of_continuousOn_compact isOpen_ball.measurableSet
      (isCompact_closedBall base radius) ball_subset_closedBall
    intro coordinate hcoordinate
    have htarget' : coordinate ∈ (chartAt SurfacePoint center).target := by
      have h := htarget hcoordinate
      rwa [EmbeddedSurface.surfaceChart_target_eq center] at h
    have hsmooth := surface.surfaceDriftInCoordinates_contDiffAt data center field hfield htarget'
    exact ((EuclideanSpace.proj index).contDiff.contDiffAt.comp coordinate hsmooth).continuousAt.continuousWithinAt
  let pullback := ChartLpTransfer.pullback (EmbeddedSurface.surfaceChartInverse center)
    (EmbeddedSurface.surfaceChartInverse_measurable center) bound hbound hdomination
  let localDerivative := fun i => (restrictL2 (Ω := region)).comp
    (H1.localPartial surface data center cutoff hsource i)
  let localDrift : H1 surface data →L[ℝ] L2D region :=
    ∑ i, (localMultiplier (fun coordinate => drift coordinate i) (hcoefficient i)).comp (localDerivative i)
  have hequal (value : H1 surface data) :
      pullback (H1.directionalMap surface data field hfield value) = localDrift value := by
    refine UniformSpace.Completion.induction_on value
      (isClosed_eq (by fun_prop) localDrift.continuous) ?_
    intro generator
    apply Lp.ext
    have hquasi : QuasiMeasurePreserving (EmbeddedSurface.surfaceChartInverse center)
        (volume.restrict region) (surface.inducedAreaMeasure data) :=
      ⟨(EmbeddedSurface.surfaceChartInverse_measurable center).aemeasurable,
        Measure.absolutelyContinuous_of_le_smul hdomination⟩
    have hglobal := hquasi.ae_eq_comp (directionalLp_ae surface data field hfield generator)
    have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 2 =>
      localMultiplier (fun coordinate => drift coordinate i) (hcoefficient i) (localDerivative i generator))
    have hproduct := ae_all_iff.mpr (fun i : Fin 2 => localMultiplier_ae
      (fun coordinate => drift coordinate i) (hcoefficient i) (localDerivative i generator))
    have hpartial := ae_all_iff.mpr (fun i : Fin 2 => H1.localPartial_coe_on_ball surface data center
      cutoff hsource base radius (ball_subset_closedBall.trans htarget) hcutoff i generator)
    have hrestriction := ae_all_iff.mpr (fun i : Fin 2 => coeFn_restrictL2 (Ω := region)
      (H1.localPartial surface data center cutoff hsource i generator))
    rw [H1.directionalMap_coe]
    filter_upwards [ChartLpTransfer.pullback_ae_eq (EmbeddedSurface.surfaceChartInverse center)
      (EmbeddedSurface.surfaceChartInverse_measurable center) bound hbound hdomination
      (directionalLp surface data field hfield generator), hglobal, hsum, hproduct, hpartial, hrestriction,
      ae_restrict_mem isOpen_ball.measurableSet]
      with coordinate hpullback hglobalPoint hsumPoint hproductPoint hpartialPoint hrestrictionPoint hcoordinate
    change _ = (∑ i, (localMultiplier (fun coordinate => drift coordinate i) (hcoefficient i)).comp
      (localDerivative i)) generator coordinate
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]
    simp only [Function.comp_apply] at hglobalPoint
    rw [hsumPoint, hpullback, hglobalPoint,
      EmbeddedSurface.surfaceChartInverse_of_mem_target center (htarget (ball_subset_closedBall hcoordinate))]
    have htarget' : coordinate ∈ (chartAt SurfacePoint center).target := by
      have h := htarget (ball_subset_closedBall hcoordinate)
      rwa [EmbeddedSurface.surfaceChart_target_eq center] at h
    change mvfderiv (I := 𝓡 2) (EnergyGenerator.toSmooth surface data generator).val
      ((extChartAt (𝓡 2) center).symm coordinate)
      (field ((extChartAt (𝓡 2) center).symm coordinate)) = _
    erw [← surface.scalar_derivative_surfaceDriftInCoordinates data center field
      (EnergyGenerator.toSmooth surface data generator).val htarget'
      ((EnergyGenerator.toSmooth surface data generator).property.mdifferentiableAt (by simp)),
      SurfaceCalculus.fderiv_eq_sum_partial]
    apply Finset.sum_congr rfl
    intro i _
    rw [hproductPoint i]
    simp only [localDerivative, ContinuousLinearMap.comp_apply, hrestrictionPoint i, hpartialPoint i, drift]
    rfl
  have hproducts := ae_all_iff.mpr (fun i : Fin 2 => localMultiplier_ae
    (fun coordinate => drift coordinate i) (hcoefficient i) (localDerivative i function))
  have hrestriction := ae_all_iff.mpr (fun i : Fin 2 => coeFn_restrictL2 (Ω := region)
    (H1.localPartial surface data center cutoff hsource i function))
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 2 =>
    localMultiplier (fun coordinate => drift coordinate i) (hcoefficient i) (localDerivative i function))
  have hclasses : (pullback (H1.directionalMap surface data field hfield function) : SurfacePoint → ℝ)
      =ᵐ[volume.restrict region] localDrift function := by rw [hequal function]
  filter_upwards [ChartLpTransfer.pullback_ae_eq (EmbeddedSurface.surfaceChartInverse center)
    (EmbeddedSurface.surfaceChartInverse_measurable center) bound hbound hdomination
    (H1.directionalMap surface data field hfield function), hproducts, hrestriction, hsum, hclasses,
    ae_restrict_mem isOpen_ball.measurableSet]
    with coordinate hpullback hproductsPoint hrestrictionPoint hsumPoint hclassPoint hcoordinate
  rw [EmbeddedSurface.surfaceChartInverse_of_mem_target center
    (htarget (ball_subset_closedBall hcoordinate))] at hpullback
  rw [← hpullback, hclassPoint]
  change (∑ i, (localMultiplier (fun coordinate => drift coordinate i) (hcoefficient i)).comp
    (localDerivative i)) function coordinate = _
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]
  rw [hsumPoint]
  apply Finset.sum_congr rfl
  intro i _
  rw [hproductsPoint i]
  simp only [localDerivative, ContinuousLinearMap.comp_apply, hrestrictionPoint i, drift]

end

end JSPPenrose.SurfaceEnergy
