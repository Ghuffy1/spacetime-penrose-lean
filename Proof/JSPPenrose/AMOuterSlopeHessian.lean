import JSPPenrose.AMOuterSlopeIdentity

/-! Uniform control of the Cartesian Hessian measured in capillary graph units. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff
variable {x : SpatialPoint} {f : Field} {H : V₂} {K : ℝ}

theorem d₁_entry (v : V₁) (i : I) : v i ^ 2 ≤ d₁ v v := by
  rw [sq]
  exact Finset.single_le_sum (f:=fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem d₂_entry (H : V₂) (i j : I) : H i j ^ 2 ≤ d₂ H H :=
  (d₁_entry (H i) j).trans (Finset.single_le_sum (f:=fun k => d₁ (H k) (H k))
    (fun _ _ => d₁_nonneg _) (Finset.mem_univ i))

theorem mv_cs (H : V₂) (v : V₁) : d₁ (mv H v) (mv H v) ≤ d₂ H H * d₁ v v := by
  unfold d₂
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (sq (d₁ (H i) v)).symm.le.trans (d₁_cs (H i) v)

theorem hess_size (h : Germ f x) :
    d₂ (hess f x) (hess f x) ≤ Wsq eye (grad f x) ^ 2 * size f x := by
  have hw := Wsq_eye_pos (grad f x)
  rw [size_identity h]
  field_simp
  rw [Wsq_eye]
  linarith only [mv_cs (hess f x) (grad f x)]

theorem cartesian_hess_bound (h : Germ f x) (hK : 0 ≤ K) (hs : size f x ≤ K ^ 2) (i j : I) :
    |hess f x i j| ≤ K * Wsq eye (grad f x) := by
  have hw := Wsq_eye_pos (grad f x)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_comm (K ^ 2)]
  exact ((d₂_entry (hess f x) i j).trans (hess_size h)).trans
    (mul_le_mul_of_nonneg_left hs (sq_nonneg _))

theorem heightLog_bound (h : Germ f x) (hs : size f x ≤ K ^ 2) :
    d₁ (grad (heightLog f) x) (grad (heightLog f) x) ≤ K ^ 2 * Wsq eye (grad f x) := by
  have ht := (size_data h).1
  unfold size at hs
  let g := grad (heightLog f) x
  have he : origGrad f x = d₁ g g - (Wsq eye (grad f x))⁻¹ * (d₁ g (grad f x)) ^ 2 := by
    rw [origGrad,bil_graphInv,bil_eye,bil_eye,sq]
  have hw := Wsq_eye_pos (grad f x)
  have h1 : d₁ g g ≤ Wsq eye (grad f x) * origGrad f x := by
    rw [he]
    field_simp
    rw [Wsq_eye]
    linarith only [d₁_cs g (grad f x)]
  rw [mul_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [ht,hs]) hw.le)

end JSPPenrose.AMOuter.Curvature
