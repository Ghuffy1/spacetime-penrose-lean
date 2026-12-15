module

public import JSPPenrose.LocalSmoothInverse
public import JSPPenrose.ShearedInteriorChart
public import JSPPenrose.EndEscape
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
Smooth coordinates across an actual artificial sphere in an asymptotic end.
The polynomial normal coordinate is the signed squared-radius defect.
Its derivative is nonsingular at the south pole, so the proved smooth
inverse theorem supplies the local chart. The normal coordinate is
positive exactly on the interior side of the sphere.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ArtificialSphereCoordinates

noncomputable section

open Filter Manifold Metric Set Submodule
open scoped Topology ContDiff Manifold RealInnerProductSpace

def pole (radius : ℝ) : SpatialPoint :=
  (-radius) • spatialDirection 0

theorem pole_norm {radius : ℝ} (hradius : 0 ≤ radius) :
    ‖pole radius‖ = radius := by
  simp only [pole, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hradius,
    spatialDirection, PiLp.norm_single, norm_one, mul_one]

theorem pole_normal (radius : ℝ) : pole radius 0 = -radius := by
  simp [pole, spatialDirection]

def radialDefect (radius : ℝ) (point : SpatialPoint) : ℝ :=
  (2 * radius)⁻¹ * (radius ^ 2 - ‖point‖ ^ 2)

def flatten (radius : ℝ) (point : SpatialPoint) : SpatialPoint :=
  point + (radialDefect radius point - point 0) • spatialDirection 0

theorem radialDefect_contDiff (radius : ℝ) :
    ContDiff ℝ ∞ (radialDefect radius) := by
  change ContDiff ℝ ∞ (fun point : SpatialPoint =>
    (2 * radius)⁻¹ * (radius ^ 2 - ‖point‖ ^ 2))
  exact contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem flatten_contDiff (radius : ℝ) : ContDiff ℝ ∞ (flatten radius) := by
  exact contDiff_id.add
    (((radialDefect_contDiff radius).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).contDiff).smul_const (spatialDirection 0))

theorem flatten_normal (radius : ℝ) (point : SpatialPoint) :
    flatten radius point 0 = radialDefect radius point := by
  simp only [flatten, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    spatialDirection, PiLp.single_apply, ite_true, mul_one]
  ring

theorem radialDefect_positive_iff {radius : ℝ} (hradius : 0 < radius)
    (point : SpatialPoint) :
    0 < radialDefect radius point ↔ ‖point‖ < radius := by
  rw [radialDefect, mul_pos_iff_of_pos_left (inv_pos.mpr (mul_pos (by norm_num) hradius)),
    sub_pos]
  exact sq_lt_sq₀ (norm_nonneg point) hradius.le

theorem radialDefect_zero_iff {radius : ℝ} (hradius : 0 < radius)
    (point : SpatialPoint) :
    radialDefect radius point = 0 ↔ ‖point‖ = radius := by
  constructor
  · intro hzero
    have hfactor : (2 * radius)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (by norm_num) hradius.ne')
    have hsquare : radius ^ 2 = ‖point‖ ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hfactor)
    exact ((sq_eq_sq₀ hradius.le (norm_nonneg point)).mp hsquare).symm
  · intro hnorm
    simp only [radialDefect, hnorm, sub_self, mul_zero]

theorem flatten_pole {radius : ℝ} (hradius : 0 < radius) :
    flatten radius (pole radius) = 0 := by
  have hdefect : radialDefect radius (pole radius) = 0 :=
    (radialDefect_zero_iff hradius _).mpr (pole_norm hradius.le)
  rw [flatten, hdefect, pole_normal]
  simp only [pole, zero_sub, neg_neg, ← add_smul, neg_add_cancel, zero_smul]

theorem radialDefect_hasFDerivAt_pole {radius : ℝ} (hradius : 0 < radius) :
    HasFDerivAt (radialDefect radius)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)) (pole radius) := by
  have hsquare := (hasStrictFDerivAt_norm_sq (pole radius)).hasFDerivAt
  have hdefect := (hsquare.const_sub (radius ^ 2)).const_mul (2 * radius)⁻¹
  apply hdefect.congr_fderiv
  ext vector
  simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, PiLp.proj_apply]
  change (2 * radius)⁻¹ * (-(2 * inner ℝ (pole radius) vector)) = vector 0
  rw [pole, real_inner_smul_left]
  simp only [spatialDirection, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real, one_mul]
  field_simp [hradius.ne'] <;> ring

theorem flatten_hasFDerivAt_pole {radius : ℝ} (hradius : 0 < radius) :
    HasFDerivAt (flatten radius) (ContinuousLinearMap.id ℝ SpatialPoint) (pole radius) := by
  have hdefect : HasFDerivAt (fun point : SpatialPoint =>
      radialDefect radius point - point 0) (0 : SpatialPoint →L[ℝ] ℝ) (pole radius) := by
    simpa only [sub_self, PiLp.proj_apply] using
      (radialDefect_hasFDerivAt_pole hradius).fun_sub
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).hasFDerivAt
  change HasFDerivAt (fun point : SpatialPoint =>
    point + (radialDefect radius point - point 0) • spatialDirection 0)
      (ContinuousLinearMap.id ℝ SpatialPoint) (pole radius)
  simpa only [id_eq, ContinuousLinearMap.zero_smulRight, add_zero] using
    (hasFDerivAt_id (pole radius)).fun_add (hdefect.smul_const (spatialDirection 0))

def rotateToPole (radius : ℝ) (center : SpatialPoint) : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint :=
  Submodule.reflection (ℝ ∙ (center - pole radius))ᗮ

theorem rotateToPole_center {radius : ℝ} (hradius : 0 ≤ radius)
    {center : SpatialPoint} (hcenter : ‖center‖ = radius) :
    rotateToPole radius center center = pole radius := by
  exact Submodule.reflection_sub (hcenter.trans (pole_norm hradius).symm)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem mem_truncation_iff_norm_lt
    (endChart : AsymptoticEnd M) {radius : ℝ} (hradius : 0 < radius)
    (hlarge : endChart.radius ≤ radius) {point : M}
    (hpoint : point ∈ endChart.chart.source) :
    point ∈ interior ((endChart.outerTail radius)ᶜ) ↔ ‖endChart.chart point‖ < radius := by
  have htail : endChart.chart.IsImage (endChart.outerTail radius)
      {coordinate : SpatialPoint | radius < ‖coordinate‖} := by
    intro original horiginal
    constructor
    · intro hnorm
      exact ⟨endChart.chart original, hnorm, endChart.chart.left_inv horiginal⟩
    · rintro ⟨coordinate, hcoordinate, hequal⟩
      have htarget : coordinate ∈ endChart.chart.target := by
        rw [endChart.chart_target]
        exact lt_of_le_of_lt hlarge hcoordinate
      rw [← hequal, endChart.chart.right_inv htarget]
      exact hcoordinate
  have hclosedBall : {coordinate : SpatialPoint | radius < ‖coordinate‖}ᶜ =
      closedBall (0 : SpatialPoint) radius := by
    ext coordinate
    simp only [mem_compl_iff, mem_setOf_eq, not_lt, mem_closedBall, dist_zero_right]
  have hinterior := htail.compl.interior
  rw [hclosedBall, interior_closedBall (0 : SpatialPoint) hradius.ne'] at hinterior
  simpa only [mem_ball, dist_zero_right] using (hinterior hpoint).symm

theorem exists_smooth_artificial_sphere_chart
    (endChart : AsymptoticEnd M) (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius) :
    ∃ chart : SmoothCoordinateChart M, ∃ coordinateRadius : ℝ,
      0 < coordinateRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) coordinateRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source,
        point ∈ interior ((endChart.outerTail radius)ᶜ) ↔ 0 < chart.chart point 0) ∧
      (∀ point ∈ chart.chart.source,
        ‖endChart.chart point‖ = radius ↔ chart.chart point 0 = 0) := by
  have hradius : 0 < radius := endChart.radius_pos.trans hlarge
  have hcenterTarget : center ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    change endChart.radius < ‖center‖
    rw [hcenter]
    exact hlarge
  let rotation := rotateToPole radius center
  have hrotationCenter : rotation center = pole radius :=
    rotateToPole_center hradius.le hcenter
  let exterior : Set SpatialPoint := {point | endChart.radius < ‖point‖}
  have hexterior : IsOpen exterior := isOpen_lt continuous_const continuous_norm
  have hpole : pole radius ∈ exterior := by
    change endChart.radius < ‖pole radius‖
    rw [pole_norm hradius.le]
    exact hlarge
  obtain ⟨localFlatten, hpoleSource, _hsourceExterior, hflattenFormula, hforward, hinverse⟩ :=
    exists_smooth_local_inverse hexterior (flatten_contDiff radius).contDiffOn hpole
      (ContinuousLinearEquiv.refl ℝ SpatialPoint) (flatten_hasFDerivAt_pole hradius)
  let euclideanChange := rotation.toHomeomorph.toOpenPartialHomeomorph.trans localFlatten
  have heuclideanForward : ContDiffOn ℝ ∞ euclideanChange euclideanChange.source := by
    change ContDiffOn ℝ ∞ (localFlatten ∘ rotation) _
    exact hforward.comp rotation.toContinuousLinearEquiv.contDiff.contDiffOn
      (fun _ hpoint => hpoint.2)
  have heuclideanInverse : ContDiffOn ℝ ∞ euclideanChange.symm euclideanChange.target := by
    change ContDiffOn ℝ ∞ (rotation.symm ∘ localFlatten.symm) _
    exact rotation.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hinverse.mono inter_subset_left)
  let chart := endChart.toSmoothCoordinateChart.changeCoordinates euclideanChange.symm
    heuclideanInverse heuclideanForward
  have hsource : chart.chart.source ⊆ endChart.chart.source := inter_subset_left
  have hcenterSource : endChart.chart.symm center ∈ chart.chart.source := by
    change endChart.chart.symm center ∈ endChart.chart.source ∧
      endChart.chart (endChart.chart.symm center) ∈ euclideanChange.source
    refine ⟨endChart.chart.map_target hcenterTarget, ?_⟩
    change endChart.chart (endChart.chart.symm center) ∈ (univ : Set SpatialPoint) ∧
      rotation (endChart.chart (endChart.chart.symm center)) ∈ localFlatten.source
    rw [endChart.chart.right_inv hcenterTarget, hrotationCenter]
    exact ⟨mem_univ _, hpoleSource⟩
  have hchartNormal (point : M) :
      chart.chart point 0 = radialDefect radius (rotation (endChart.chart point)) := by
    change localFlatten (rotation (endChart.chart point)) 0 = _
    rw [hflattenFormula, flatten_normal]
  have hchartCenter : chart.chart (endChart.chart.symm center) = 0 := by
    change localFlatten (rotation (endChart.chart (endChart.chart.symm center))) = 0
    rw [endChart.chart.right_inv hcenterTarget, hrotationCenter, hflattenFormula, flatten_pole hradius]
  have hzeroTarget : (0 : SpatialPoint) ∈ chart.chart.target := by
    rw [← hchartCenter]
    exact chart.chart.map_source hcenterSource
  obtain ⟨coordinateRadius, hcoordinateRadius, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (chart.chart.open_target.mem_nhds hzeroTarget)
  refine ⟨chart, coordinateRadius, hcoordinateRadius, hcenterSource, hchartCenter,
    hball, hsource, ?_, ?_⟩
  · intro point hpoint
    rw [mem_truncation_iff_norm_lt endChart hradius hlarge.le (hsource hpoint),
      hchartNormal, radialDefect_positive_iff hradius, rotation.norm_map]
  · intro point _hpoint
    rw [hchartNormal, radialDefect_zero_iff hradius, rotation.norm_map]

end

end JSPPenrose.ArtificialSphereCoordinates
