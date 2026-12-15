import JSPPenrose.ExteriorRayStrength

/-! A normalized escaping sequence cannot violate the weighted differential inequality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

theorem positive_total {T : CovariantTensor} {p : CartesianPoint} {e s : ℝ}
    (hs : s ≠ 0) (hn : e + ‖T‖ + ‖p‖ = 1) :
    0 < (∑ k, 2 * ∑ j, (T j k)^2) + (∑ j, (s * p j)^2) + e^2 := by
  by_contra! h
  have hp : 0 ≤ ∑ j, (s * p j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ ∑ k, 2 * ∑ j, (T j k)^2 := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : e = 0 := by nlinarith only [ht,hp,h]
  have pz : p = 0 := by
    funext j
    have le : (s * p j)^2 ≤ ∑ k, (s * p k)^2 :=
      Finset.single_le_sum (f:=fun k => (s * p k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have eq : s * p j = 0 := by nlinarith only [ht,h,le,sq_nonneg e]
    exact (mul_eq_zero.mp eq).resolve_left hs
  have tz : T = 0 := by
    ext j k
    have le : 2 * ∑ i, (T i k)^2 ≤ ∑ l, 2 * ∑ i, (T i l)^2 :=
      Finset.single_le_sum (f:=fun l => 2 * ∑ i, (T i l)^2)
        (fun _ _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (Finset.mem_univ k)
    have le' : (T j k)^2 ≤ ∑ i, (T i k)^2 :=
      Finset.single_le_sum (f:=fun i => (T i k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    change T j k = 0
    nlinarith only [hp,h,le,le',sq_nonneg e]
  simp [pz,tz,he] at hn

theorem Ray.obstruction {s e : ℝ} (hs : s ≠ 0) (b : ℕ → ℝ)
    (hb : Tendsto (fun i => (R.a i)⁻¹ * b i) atTop (𝓝 e))
    (hn : e + ‖R.T‖ + ‖R.p‖ = 1) :
    ∀ᶠ i in atTop, -(b i)^2 <
      strength (D.A (R.u i)) (R.u i).f (R.u i).z s (R.m i) (R.x i) := by
  have h := (R.strength_limit s).add (hb.pow 2)
  filter_upwards [h.eventually (Ioi_mem_nhds (positive_total hs hn))] with i hi
  rw [mul_pow,← mul_add] at hi
  have hz := pos_of_mul_pos_right hi (sq_nonneg _)
  linarith only [hz]

end JSPPenrose.FixedProfileJet.Exterior
