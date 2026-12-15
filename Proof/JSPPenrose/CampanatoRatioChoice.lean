module

public import JSPPenrose.CampanatoBallGeometry

/-!
A fixed ratio depending only on the harmonic comparison constant makes
the normalized excess coefficient at most one quarter.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

def campanatoRatio (harmonicConstant : ℝ) : ℝ :=
  1 / (4 * (1 + 4 * harmonicConstant * (4096 : ℝ) ^ 3 *
    volume.real (closedBall (0 : SpatialPoint) 2)))

theorem campanatoRatio_positive (harmonicConstant : ℝ) (hconstant : 0 ≤ harmonicConstant) :
    0 < campanatoRatio harmonicConstant := by
  unfold campanatoRatio
  positivity

theorem campanatoRatio_lt_half (harmonicConstant : ℝ) (hconstant : 0 ≤ harmonicConstant) :
    campanatoRatio harmonicConstant < 1 / 2 := by
  have hnonnegative : 0 ≤ 4 * harmonicConstant * (4096 : ℝ) ^ 3 *
      volume.real (closedBall (0 : SpatialPoint) 2) := by positivity
  unfold campanatoRatio
  apply (div_lt_iff₀ (by positivity :
    0 < 4 * (1 + 4 * harmonicConstant * (4096 : ℝ) ^ 3 *
      volume.real (closedBall (0 : SpatialPoint) 2)))).mpr
  nlinarith only [hnonnegative]

theorem normalized_harmonic_factor (harmonicConstant ratio : ℝ) (hratio : 0 < ratio) :
    (4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)) *
      (((ratio / 8192) ^ 3)⁻¹) =
    (4 * harmonicConstant * (4096 : ℝ) ^ 3 *
      volume.real (closedBall (0 : SpatialPoint) 2)) * ratio := by
  have hvolume := volume_real_closedBall_affine (0 : SpatialPoint)
    (by positivity : 0 < ratio / 2) 2
  have hradius : ratio / 2 * 2 = ratio := by ring
  rw [hradius] at hvolume
  rw [hvolume]
  field_simp [hratio.ne']
  ring

theorem campanatoRatio_absorption (harmonicConstant : ℝ) (hconstant : 0 ≤ harmonicConstant) :
    (4 * harmonicConstant * campanatoRatio harmonicConstant *
      volume.real (closedBall (0 : SpatialPoint) (campanatoRatio harmonicConstant))) *
      (((campanatoRatio harmonicConstant / 8192) ^ 3)⁻¹) ≤ 1 / 4 := by
  rw [normalized_harmonic_factor harmonicConstant _ (campanatoRatio_positive harmonicConstant hconstant)]
  let constant := 4 * harmonicConstant * (4096 : ℝ) ^ 3 *
    volume.real (closedBall (0 : SpatialPoint) 2)
  have hnonnegative : 0 ≤ constant := by dsimp [constant]; positivity
  change constant * (1 / (4 * (1 + constant))) ≤ 1 / 4
  rw [mul_one_div]
  apply (div_le_iff₀ (by positivity : 0 < 4 * (1 + constant))).mpr
  nlinarith only [hnonnegative]

end

end JSPPenrose.CompactFlatHessian
