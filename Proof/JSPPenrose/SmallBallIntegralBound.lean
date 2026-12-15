module

public import JSPPenrose.CoordinateConstraints
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Bounds for integral averages on shrinking balls give a pointwise bound
for a continuous function. The squared-norm form applies directly to
continuous Hessian fields after the Campanato iteration.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

theorem value_le_of_shrinking_ball_integral_bounds
    (function : SpatialPoint → ℝ) (center : SpatialPoint) (outerRadius bound : ℝ)
    (houter : 0 < outerRadius)
    (hcontinuous : ContinuousOn function (closedBall center outerRadius))
    (radii : ℕ → ℝ) (hradii : ∀ index, 0 < radii index)
    (hlimit : Tendsto radii atTop (𝓝 0))
    (hbound : ∀ index,
      (∫ point in closedBall center (radii index), function point) ≤
        bound * volume.real (closedBall center (radii index))) :
    function center ≤ bound := by
  by_contra hnot
  have hstrict : bound < function center := lt_of_not_ge hnot
  let middle := (bound + function center) / 2
  have hmiddle : bound < middle := by dsimp only [middle]; linarith
  have hvalue : middle < function center := by dsimp only [middle]; linarith
  have hnear : {point : SpatialPoint | middle < function point} ∈ 𝓝 center :=
    (hcontinuous.continuousAt (closedBall_mem_nhds center houter)).eventually
      (eventually_gt_nhds hvalue)
  obtain ⟨radius, hradius, hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  have hlargeIndex : ∀ᶠ index in atTop, radii index < min radius outerRadius :=
    hlimit.eventually (eventually_lt_nhds (lt_min hradius houter))
  obtain ⟨index, hindex⟩ := hlargeIndex.exists
  have hball : closedBall center (radii index) ⊆ closedBall center outerRadius :=
    closedBall_subset_closedBall ((lt_min_iff.mp hindex).2.le)
  have hminimum : ∀ point ∈ closedBall center (radii index), middle ≤ function point := by
    intro point hpoint
    exact (hsmall (closedBall_subset_closedBall ((lt_min_iff.mp hindex).1.le) hpoint)).le
  have hfinite : volume (closedBall center (radii index)) ≠ ⊤ :=
    (isCompact_closedBall center (radii index)).measure_ne_top
  have hpositive : 0 < volume.real (closedBall center (radii index)) := by
    exact ENNReal.toReal_pos (measure_closedBall_pos volume center (hradii index)).ne' hfinite
  have hintegral := setIntegral_mono_on
    (integrableOn_const hfinite)
    ((hcontinuous.mono hball).integrableOn_compact (isCompact_closedBall _ _))
    isClosed_closedBall.measurableSet hminimum
  have hfinal := hintegral.trans (hbound index)
  simp only [setIntegral_const, smul_eq_mul] at hfinal
  have hproducts : middle * volume.real (closedBall center (radii index)) ≤
      bound * volume.real (closedBall center (radii index)) := by
    nlinarith only [hfinal]
  exact (not_le_of_gt hmiddle) ((mul_le_mul_iff_left₀ hpositive).mp hproducts)

theorem norm_le_of_shrinking_ball_square_integral_bounds
    {F : Type*} [NormedAddCommGroup F]
    (field : SpatialPoint → F) (center : SpatialPoint) (outerRadius bound : ℝ)
    (houter : 0 < outerRadius) (hboundNonnegative : 0 ≤ bound)
    (hcontinuous : ContinuousOn field (closedBall center outerRadius))
    (radii : ℕ → ℝ) (hradii : ∀ index, 0 < radii index)
    (hlimit : Tendsto radii atTop (𝓝 0))
    (hbound : ∀ index,
      (∫ point in closedBall center (radii index), ‖field point‖ ^ 2) ≤
        bound ^ 2 * volume.real (closedBall center (radii index))) :
    ‖field center‖ ≤ bound := by
  have hsquare := value_le_of_shrinking_ball_integral_bounds
    (fun point => ‖field point‖ ^ 2) center outerRadius (bound ^ 2)
    houter (hcontinuous.norm.pow 2) radii hradii hlimit hbound
  exact (sq_le_sq₀ (norm_nonneg _) hboundNonnegative).mp hsquare

end

end JSPPenrose
