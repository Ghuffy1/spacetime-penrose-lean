module

public import JSPPenrose.BoundaryMetricUniform
public import JSPPenrose.SmoothSurfaceDeformation

/-!
The inward deformation approximates the area of every smooth enclosing
surface from above. Thus allowing contact with the original boundary gives
the same minimum area as using smooth interior enclosing surfaces.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Filter Manifold Metric Set Topology
open scoped Topology ContDiff Manifold NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem exists_interior_enclosing_area_le (data : SmoothInitialData M)
    (surface : SmoothClosedSurface M) (hsurface : surface ∈ data.smoothEnclosingSurfaces)
    {factor : ℝ} (hfactor : 1 < factor) :
    ∃ interiorSurface ∈ data.interiorSmoothEnclosingSurfaces,
      interiorSurface.realArea data ≤ factor ^ 6 * surface.realArea data := by
  obtain ⟨pushes, points, hcover⟩ := data.exists_boundaryPushCover
  let : EMetricSpace M := data.metricEMetricSpace
  let constant : ℝ≥0 := ⟨factor ^ 3, by positivity⟩
  have hlipschitz := data.eventually_push_lipschitz pushes points hfactor
  obtain ⟨epsilon, hepsilon, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hlipschitz
  let parameter := min epsilon (BoundaryPushFamily.radius pushes points) / 2
  have hminimum : 0 < min epsilon (BoundaryPushFamily.radius pushes points) :=
    lt_min hepsilon (BoundaryPushFamily.radius_pos pushes points)
  have hpositive : 0 < parameter := half_pos hminimum
  have hparameter : parameter < BoundaryPushFamily.radius pushes points :=
    (half_lt_self hminimum).trans_le (min_le_right _ _)
  have hparameterEpsilon : parameter < epsilon :=
    (half_lt_self hminimum).trans_le (min_le_left _ _)
  have hmap : LipschitzWith constant (BoundaryPushFamily.compose pushes points parameter) :=
    hsmall ⟨by simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpositive]
      using hparameterEpsilon, ⟨hpositive.le, hparameter⟩⟩
  let interiorSurface := surface.push pushes points hpositive.le hparameter
  refine ⟨interiorSurface, ⟨surface.push_encloses hsurface pushes points hcover hpositive hparameter,
    surface.push_disjoint_boundary pushes points hcover hpositive hparameter⟩, ?_⟩
  have harea : interiorSurface.realArea data ≤ (factor ^ 3) ^ 2 * surface.realArea data :=
    surface.image_realArea_le data (BoundaryPushFamily.compose pushes points parameter)
      (BoundaryPushFamily.compose_contMDiff pushes points hpositive.le hparameter)
      (BoundaryPushFamily.compose_isClosedEmbedding pushes points hpositive.le hparameter).isEmbedding
      (BoundaryPushFamily.compose_mfderiv_injective pushes points hpositive.le hparameter)
      hmap.lipschitzOnWith
  calc
    interiorSurface.realArea data ≤ (factor ^ 3) ^ 2 * surface.realArea data := harea
    _ = factor ^ 6 * surface.realArea data := by ring

theorem minimumInteriorSmoothEnclosingArea_le_factor (data : SmoothInitialData M)
    {factor : ℝ} (hfactor : 1 < factor) :
    data.minimumInteriorSmoothEnclosingArea ≤ factor ^ 6 * data.minimumSmoothEnclosingArea := by
  have hcomparison := minimumEnclosingArea_comparison
    (original := data.interiorSmoothEnclosingSurfaces) (modified := data.smoothEnclosingSurfaces)
    (originalArea := fun surface => surface.realArea data)
    (modifiedArea := fun surface => surface.realArea data) (factor := factor ^ 6) (by positivity)
    (fun surface _ => surface.realArea_nonneg data) data.smoothEnclosingSurfaces_nonempty
    (fun surface hsurface => data.exists_interior_enclosing_area_le surface hsurface hfactor)
  exact hcomparison

theorem minimumSmoothEnclosingArea_eq_interior (data : SmoothInitialData M) :
    data.minimumSmoothEnclosingArea = data.minimumInteriorSmoothEnclosingArea := by
  have hcontinuous : Continuous (fun factor : ℝ => factor ^ 6 * data.minimumSmoothEnclosingArea) := by
    fun_prop
  have hlimit : Tendsto (fun factor : ℝ => factor ^ 6 * data.minimumSmoothEnclosingArea)
      (𝓝[>] 1) (𝓝 data.minimumSmoothEnclosingArea) := by
    simpa only [one_pow, one_mul] using
      (hcontinuous.tendsto 1).mono_left nhdsWithin_le_nhds
  have hinterior : data.minimumInteriorSmoothEnclosingArea ≤ data.minimumSmoothEnclosingArea := by
    apply ge_of_tendsto hlimit
    filter_upwards [self_mem_nhdsWithin] with factor hfactor
    exact data.minimumInteriorSmoothEnclosingArea_le_factor hfactor
  have hfull := minimumEnclosingArea_comparison
    (original := data.smoothEnclosingSurfaces) (modified := data.interiorSmoothEnclosingSurfaces)
    (originalArea := fun surface => surface.realArea data)
    (modifiedArea := fun surface => surface.realArea data) (factor := (1 : ℝ)) (by norm_num)
    (fun surface _ => surface.realArea_nonneg data) data.interiorSmoothEnclosingSurfaces_nonempty
    (fun surface hsurface => ⟨surface, hsurface.1, by simp only [one_mul, le_refl]⟩)
  exact le_antisymm (by
    simpa only [minimumSmoothEnclosingArea, minimumInteriorSmoothEnclosingArea, one_mul]
      using hfull) hinterior

end

end JSPPenrose.SmoothInitialData
