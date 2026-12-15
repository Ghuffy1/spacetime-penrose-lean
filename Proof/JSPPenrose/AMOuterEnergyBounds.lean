import JSPPenrose.AMOuterAtCentre

/-! Uniform two-sided comparison for each fixed angle weight. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def size (f : Field) (x : SpatialPoint) := origCurv f x + origGrad f x
def floorCoeff (e : ℝ) := weight e 0 * (3/7 : ℝ)
def ceilCoeff (e : ℝ) := Real.exp (-(Real.log e / e)) * 4

theorem floor_pos (e : ℝ) : 0 < floorCoeff e := mul_pos (weight_pos _ _) (by norm_num)
theorem ceil_pos (e : ℝ) : 0 < ceilCoeff e := mul_pos (Real.exp_pos _) (by norm_num)

variable {f g : Field} {x : SpatialPoint} {r e : ℝ} {L : Plane}

theorem Aligned.size (H : Aligned f x r L g) : r^2 * Curvature.size f x = localSize L g := by
  rw [Curvature.size,mul_add,H.curvature,H.gradient]; rfl

theorem size_data (hf : Germ f x) :
    0 ≤ origCurv f x ∧ 0 ≤ origGrad f x ∧ origAxial f x ^ 2 ≤ origGrad f x := by
  obtain ⟨g,H⟩ := aligned_exists hf zero_lt_one
  have hs := H.curvature
  have hq := H.gradient
  have hz := H.axial
  simp only [one_pow,one_mul] at hs hq hz
  rw [hs,hq,hz]
  let L := graphPlane (grad f x)
  refine ⟨d₂_nonneg _, d₁_nonneg _,(d₁_cs _ _).trans ?_⟩
  exact mul_le_of_le_one_left (d₁_nonneg _) (show d₁ L.v L.v ≤ 1 by
    linarith only [L.vert,sq_nonneg L.a])

theorem size_nonneg_at (hf : Germ f x) : 0 ≤ size f x :=
  add_nonneg (size_data hf).1 (size_data hf).2.1

theorem heightLog_nonpos (f : Field) (x : SpatialPoint) : heightLog f x ≤ 0 := by
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (Real.log_nonneg (le_add_of_nonneg_right (d₁_nonneg _)))

theorem energy_bounds (hf : Germ f x) (he : 0 < e) :
    floorCoeff e * size f x ≤ energy e f x ∧ energy e f x ≤ ceilCoeff e * size f x := by
  obtain ⟨hs,hq,hz⟩ := size_data hf
  have hp := heightLog_nonpos f x
  have hn := weight_pos e (heightLog f x)
  have ht := tilt_nonneg (blend e (heightLog f x))
  have hu : tilt (blend e (heightLog f x)) ≤ 3 := by
    unfold tilt
    have h := blend_nonneg he (heightLog f x)
    have k := blend_le_one he (heightLog f x)
    nlinarith
  unfold energy floorCoeff ceilCoeff
  rw [mul_assoc (weight e 0),mul_assoc (Real.exp _)]
  constructor
  · apply mul_le_mul (weight_floor he hp) _ (mul_nonneg (by norm_num) (size_nonneg_at hf)) hn.le
    unfold size
    linarith only [hq,mul_nonneg ht (mul_self_nonneg (origAxial f x))]
  · refine (mul_le_mul_of_nonneg_left ?_ hn.le).trans
      (mul_le_mul_of_nonneg_right (weight_ceiling he _) (mul_nonneg (by norm_num) (size_nonneg_at hf)))
    unfold size
    linarith only [hs,hz,mul_le_mul_of_nonneg_right hu (mul_self_nonneg (origAxial f x))]

end JSPPenrose.AMOuter.Curvature
