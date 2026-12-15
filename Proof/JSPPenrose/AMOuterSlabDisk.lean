import JSPPenrose.AMOuterSlabScale

/-! Strict positive trace of the reversed saddle on the limiting disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

namespace Slab
open Sheets

variable {G H A : V₂} {X Y Z : V₁} {D : Background}
    {p z y : SpatialPoint} {e : I} {d : SpatialPoint →L[ℝ] ℝ}
    {a b u f χ : Field} {ν M ρ δ s h t k W β : ℝ}

theorem head_flat (hy : d y = 0) : head d y = 1 - ‖y‖^2 := by
  simp [head,saddle,hy]

theorem blade_flat (hy : d y = 0) : blade d y = (2:ℝ) • raw y := by
  ext i
  simp [blade,grad,pd_saddle,hy,raw]

theorem length_flat (hy : d y = 0) : 0 < length eye d y := by
  have hh : d₁ (raw y) (raw y) = ‖y‖^2 := norm_raw y
  rw [length,head_flat hy,blade_flat hy,bil_eye,d₁_smul_left,d₁_smul_right,hh]
  rw [Real.sqrt_pos]
  rcases (norm_nonneg y).eq_or_lt with h|h
  · rw [← h]; norm_num
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

theorem trace_flat (he : |d (spatialDirection e)| = 1) (p : SpatialPoint) :
    10 ≤ - d₂ eye (hess (saddle p d) p) := by
  rw [hess_saddle,d₂_sub_right,d₂_smul_right,d₂_smul_right,eye_eye,d₂_ot,mv_eye]
  have hd : 1 ≤ d₁ (slope d) (slope d) := size_slope he
  linarith only [hd]

theorem projection_flat (hy : d y = 0) (p : SpatialPoint) :
    0 ≤ bil (hess (saddle p d) p) (projectedSlope eye d y) (projectedSlope eye d y) := by
  have ht : d₁ (raw y) (slope d) = 0 := (dot_slope d y).trans hy
  have hd : d₁ (projectedSlope eye d y) (slope d) = 0 := by
    rw [projectedSlope,mv_eye,blade_flat hy,d₁_smul_left,d₁_smul_left,ht,mul_zero,mul_zero]
  rw [hess_saddle,bil_sub,bil_smul,bil_smul,bil_ot,hd,mul_zero,mul_zero,sub_zero,bil_eye]
  exact mul_nonneg zero_le_two (d₁_nonneg _)

theorem bent_center (D : Background) (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) :
    bent D p d p = hess (saddle p d) p := by
  have hh : grad (saddle p d) p = 0 := by ext; simp [grad,pd_saddle]
  rw [bent,hh,show gammaAt D p 0 = 0 by ext; simp [gammaAt],sub_zero]

theorem strict_flat (D : Background) (p : SpatialPoint) (he : |d (spatialDirection e)| = 1)
    (hy : d y = 0) :
    0 < -d₂ eye (bent D p d p) ∧
    4*head d y ^ 3 < -d₂ eye (bent D p d p) +
      bil (bent D p d p) (projectedSlope eye d y) (projectedSlope eye d y) := by
  rw [bent_center]
  have h := trace_flat he p
  have hs : head d y ^ 3 ≤ 1 := by
    have hu : head d y ≤ 1 := by rw [head_flat hy]; exact sub_le_self _ (sq_nonneg _)
    exact (Odd.strictMono_pow (by decide : Odd 3)).monotone hu |>.trans (by norm_num)
  constructor <;> linarith only [h,projection_flat hy p,hs]

end Slab

end Pinning

end JSPPenrose.AMOuter.Curvature
