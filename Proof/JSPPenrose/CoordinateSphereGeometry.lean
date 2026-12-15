module

public import JSPPenrose.QuadraticLevelExpansion
public import JSPPenrose.InteriorSmoothEmbedding
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
Coordinate spheres in the asymptotic end are actual embedded surfaces.
Their outward radial unit normal is constructed from the quadratic
coordinate defining function. Its two signed null expansions are
positive on all sufficiently far spheres.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Function Manifold Metric Set Topology
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

local instance : Fact (Module.finrank ℝ SpatialPoint = 2 + 1) := ⟨by simp [SpatialPoint]⟩

def coordinateSphereMap (endChart : AsymptoticEnd M) (radius : ℝ)
    (direction : SpatialUnitSphere) : M :=
  endChart.chart.symm (radius • (direction : SpatialPoint))

theorem coordinateSphereMap_target (endChart : AsymptoticEnd M) {radius : ℝ}
    (hradius : endChart.radius < radius) (direction : SpatialUnitSphere) :
    radius • (direction : SpatialPoint) ∈ endChart.chart.target := by
  have hpositive := endChart.radius_pos.trans hradius
  rw [endChart.chart_target]
  change endChart.radius < ‖radius • (direction : SpatialPoint)‖
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hpositive,
    norm_eq_of_mem_sphere direction, mul_one] using hradius

theorem coordinateSphereMap_norm (endChart : AsymptoticEnd M) {radius : ℝ}
    (hradius : endChart.radius < radius) (direction : SpatialUnitSphere) :
    ‖endChart.chart (endChart.coordinateSphereMap radius direction)‖ = radius := by
  rw [coordinateSphereMap, endChart.chart.right_inv (endChart.coordinateSphereMap_target hradius direction),
    norm_smul, Real.norm_eq_abs, abs_of_pos (endChart.radius_pos.trans hradius),
    norm_eq_of_mem_sphere direction, mul_one]

theorem coordinateSphereMap_smooth (endChart : AsymptoticEnd M) {radius : ℝ}
    (hradius : endChart.radius < radius) :
    ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (endChart.coordinateSphereMap radius) := by
  have hscaled : ContMDiff (𝓡 2) 𝓘(ℝ, SpatialPoint) ∞
      (fun direction : SpatialUnitSphere => radius • (direction : SpatialPoint)) :=
    by
      simpa +instances only [Function.comp_def, id_eq] using!
        ((contDiff_id : ContDiff ℝ ∞ (fun vector : SpatialPoint => vector)).const_smul radius).comp_contMDiff
          (contMDiff_coe_sphere (m := ∞) (n := 2))
  intro direction
  exact (endChart.inverse_smooth.contMDiffAt
    (endChart.chart.open_target.mem_nhds (endChart.coordinateSphereMap_target hradius direction))).comp
      direction (hscaled direction)

theorem coordinateSphereMap_isEmbedding (endChart : AsymptoticEnd M) {radius : ℝ}
    (hradius : endChart.radius < radius) :
    IsEmbedding (endChart.coordinateSphereMap radius) := by
  let dilation : SpatialPoint ≃L[ℝ] SpatialPoint :=
    (LinearEquiv.smulOfNeZero ℝ SpatialPoint radius (endChart.radius_pos.trans hradius).ne').toContinuousLinearEquiv
  have hscaled : IsEmbedding (fun direction : SpatialUnitSphere => radius • (direction : SpatialPoint)) :=
    by
      simpa +instances only [dilation, ContinuousLinearEquiv.coe_toHomeomorph,
        LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.smulOfNeZero_apply,
        Function.comp_def] using!
          (dilation.toHomeomorph.isEmbedding.comp
            (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : SpatialUnitSphere → SpatialPoint)))
  exact endChart.chart.symm.isEmbedding_restrict.comp
    (hscaled.codRestrict endChart.chart.target (endChart.coordinateSphereMap_target hradius))

theorem coordinateSphereMap_differential_injective (endChart : AsymptoticEnd M) {radius : ℝ}
    (hradius : endChart.radius < radius) (direction : SpatialUnitSphere) :
    Injective (mfderiv (𝓡 2) (𝓡∂ 3) (endChart.coordinateSphereMap radius) direction) := by
  let dilation : SpatialPoint ≃L[ℝ] SpatialPoint :=
    (LinearEquiv.smulOfNeZero ℝ SpatialPoint radius (endChart.radius_pos.trans hradius).ne').toContinuousLinearEquiv
  have hinclusion : MDifferentiableAt (𝓡 2) 𝓘(ℝ, SpatialPoint)
      (Subtype.val : SpatialUnitSphere → SpatialPoint) direction :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiableAt (by simp)
  have hscaled : MDifferentiableAt (𝓡 2) 𝓘(ℝ, SpatialPoint)
      (dilation ∘ (Subtype.val : SpatialUnitSphere → SpatialPoint)) direction :=
    dilation.mdifferentiableAt.comp direction hinclusion
  change Injective (mfderiv (𝓡 2) (𝓡∂ 3)
    (endChart.chart.symm ∘ dilation ∘ (Subtype.val : SpatialUnitSphere → SpatialPoint)) direction)
  rw [mfderiv_comp direction
    (endChart.chart_differentiable.mdifferentiableAt_symm
      (endChart.coordinateSphereMap_target hradius direction)) hscaled,
    mfderiv_comp direction dilation.mdifferentiableAt hinclusion, dilation.mfderiv_eq]
  apply (endChart.inverseDifferential_injective (endChart.coordinateSphereMap_target hradius direction)).comp
  apply dilation.injective.comp
  exact mfderiv_coe_sphere_injective direction

def coordinateSphere (endChart : AsymptoticEnd M) (radius : ℝ) (hradius : endChart.radius < radius) :
    EmbeddedSurface M SpatialUnitSphere where
  map := endChart.coordinateSphereMap radius
  smoothEmbedding := isSmoothEmbedding_of_interior _ (endChart.coordinateSphereMap_smooth hradius)
    (endChart.coordinateSphereMap_isEmbedding hradius)
    (endChart.coordinateSphereMap_differential_injective hradius)
    (fun direction => endChart.source_subset_interior
      (endChart.chart.map_target (endChart.coordinateSphereMap_target hradius direction)))

theorem coordinateSphere_compact (endChart : AsymptoticEnd M) (radius : ℝ)
    (hradius : endChart.radius < radius) :
    IsCompact (range (endChart.coordinateSphere radius hradius).map) :=
  isCompact_range (endChart.coordinateSphereMap_smooth hradius).continuous

theorem coordinateSphere_range (endChart : AsymptoticEnd M) (radius : ℝ)
    (hradius : endChart.radius < radius) :
    range (endChart.coordinateSphere radius hradius).map =
      endChart.chart.source ∩ {point : M | ‖endChart.chart point‖ = radius} := by
  ext point
  constructor
  · rintro ⟨direction, rfl⟩
    exact ⟨endChart.chart.map_target (endChart.coordinateSphereMap_target hradius direction),
      endChart.coordinateSphereMap_norm hradius direction⟩
  · rintro ⟨hsource, hnorm⟩
    have hpositive := endChart.radius_pos.trans hradius
    let direction : SpatialUnitSphere := ⟨radius⁻¹ • endChart.chart point, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpositive), hnorm, inv_mul_cancel₀ hpositive.ne']⟩
    refine ⟨direction, ?_⟩
    change endChart.chart.symm (radius • (radius⁻¹ • endChart.chart point)) = point
    rw [smul_smul, mul_inv_cancel₀ hpositive.ne', one_smul, endChart.chart.left_inv hsource]

def coordinateSphereRadialNormal (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (radius : ℝ) (hradius : endChart.radius < radius) :
    (endChart.coordinateSphere radius hradius).UnitNormalField data where
  value direction := data.unitGradient endChart.toSmoothCoordinateChart.quadraticCoordinateRadius
    (endChart.coordinateSphereMap radius direction)
  isUnitNormal direction := by
    have htarget := endChart.coordinateSphereMap_target hradius direction
    have hnonzero : radius • (direction : SpatialPoint) ≠ 0 := by
      have hnorm : ‖radius • (direction : SpatialPoint)‖ = radius := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (endChart.radius_pos.trans hradius),
          norm_eq_of_mem_sphere direction, mul_one]
      exact norm_pos_iff.mp (by rw [hnorm]; exact endChart.radius_pos.trans hradius)
    apply data.unitGradient_isUnitNormalAt (endChart.coordinateSphere radius hradius) direction
      (endChart.toSmoothCoordinateChart.quadraticCoordinateRadius_smoothAt
        (endChart.chart.map_target htarget))
      (endChart.toSmoothCoordinateChart.quadraticCoordinateRadius_regular htarget hnonzero)
    apply Eventually.of_forall
    intro other
    change quadraticRadius (endChart.chart (endChart.coordinateSphereMap radius other)) =
      quadraticRadius (endChart.chart (endChart.coordinateSphereMap radius direction))
    unfold quadraticRadius
    rw [endChart.coordinateSphereMap_norm hradius other,
      endChart.coordinateSphereMap_norm hradius direction]
  exists_extension direction := by
    have htarget := endChart.coordinateSphereMap_target hradius direction
    have hnonzero : radius • (direction : SpatialPoint) ≠ 0 := by
      intro hzero
      have hnorm := congrArg norm hzero
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (endChart.radius_pos.trans hradius),
        norm_eq_of_mem_sphere direction, mul_one, norm_zero] at hnorm
      exact (endChart.radius_pos.trans hradius).ne' hnorm
    exact ⟨data.unitGradient endChart.toSmoothCoordinateChart.quadraticCoordinateRadius,
      data.unitGradient_smooth
        (endChart.toSmoothCoordinateChart.quadraticCoordinateRadius_smoothAt
          (endChart.chart.map_target htarget))
        (endChart.toSmoothCoordinateChart.quadraticCoordinateRadius_regular htarget hnonzero),
      Eventually.of_forall fun _ => rfl⟩

theorem coordinateSphereRadialNormal_outward (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (radius : ℝ) (hradius : endChart.radius < radius) (direction : SpatialUnitSphere) :
    0 < mvfderiv (I := 𝓡∂ 3) endChart.toSmoothCoordinateChart.quadraticCoordinateRadius
      ((endChart.coordinateSphere radius hradius).map direction)
      ((endChart.coordinateSphereRadialNormal data radius hradius).value direction) := by
  apply data.unitGradient_derivative_pos
  apply endChart.toSmoothCoordinateChart.quadraticCoordinateRadius_regular
    (endChart.coordinateSphereMap_target hradius direction)
  intro hzero
  have hnorm := congrArg norm hzero
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (endChart.radius_pos.trans hradius),
    norm_eq_of_mem_sphere direction, mul_one, norm_zero] at hnorm
  exact (endChart.radius_pos.trans hradius).ne' hnorm

theorem exists_coordinateSphere_positive_expansions (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ cutoff > (0 : ℝ), endChart.radius ≤ cutoff ∧
      ∀ radius, cutoff < radius → ∀ (hradius : endChart.radius < radius)
        (direction : SpatialUnitSphere) (sign : HorizonSign),
        0 < (endChart.coordinateSphereRadialNormal data radius hradius).nullExpansion sign direction := by
  obtain ⟨cutoff, hcutoff, hend, hpositive⟩ :=
    endChart.exists_positive_quadratic_level_expansions data hdecay
  refine ⟨cutoff, hcutoff, hend, ?_⟩
  intro radius hradius hlarge direction sign
  have htarget := endChart.coordinateSphereMap_target hlarge direction
  have hnonzero : radius • (direction : SpatialPoint) ≠ 0 := by
    intro hzero
    have hnorm := congrArg norm hzero
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (endChart.radius_pos.trans hlarge),
      norm_eq_of_mem_sphere direction, mul_one, norm_zero] at hnorm
    exact (endChart.radius_pos.trans hlarge).ne' hnorm
  rw [(endChart.coordinateSphereRadialNormal data radius hlarge).nullExpansion_eq_of_extension
    sign direction (data.unitGradient endChart.toSmoothCoordinateChart.quadraticCoordinateRadius)
    ((data.unitGradient_smooth
      (endChart.toSmoothCoordinateChart.quadraticCoordinateRadius_smoothAt (endChart.chart.map_target htarget))
      (endChart.toSmoothCoordinateChart.quadraticCoordinateRadius_regular htarget hnonzero)).mdifferentiableAt
        (by simp)) (Eventually.of_forall fun _ => rfl)]
  exact hpositive SpatialUnitSphere (endChart.coordinateSphere radius hlarge) direction
    (radius • (direction : SpatialPoint))
    (by simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (endChart.radius_pos.trans hlarge),
      norm_eq_of_mem_sphere direction, mul_one] using hradius) rfl sign

end

end JSPPenrose.AsymptoticEnd
