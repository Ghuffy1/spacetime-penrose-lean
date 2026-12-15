import JSPPenrose.AMOuterSlope

/-! Differentiating the Euclidean angle correction in the graph frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {R : Coefficients} {h : Seq} {A : V₂} {T : V₃}

theorem stretch_pos (h : Seq) (n : ℕ) (p : SpatialPoint) : 0 < stretch h n p := by
  exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem stretch_germ {n : ℕ} {p : SpatialPoint} (hs : Germ (h n) p) :
    Germ (stretch h n) p :=
  (germ_const _ _).add (germ_sum fun i => (hs.pdiff i).mul (hs.pdiff i))

theorem correction_deriv {n : ℕ} {p : SpatialPoint} (hs : Germ (h n) p) (i : I) :
    der (correctionLog h) i n p =
      0 - damping h n p * ∑ j, der h j n p * sf h i j n p := by
  have ht := stretch_germ hs
  have hz := (stretch_pos h n p).ne'
  have hu := pd_unary ht (Real.hasDerivAt_log hz) i
  have he : pd i (stretch h n) p = 2 * ∑ j, der h j n p * sf h i j n p := by
    have hd (j : I) := (hs.pdiff j).mul (hs.pdiff j)
    unfold stretch
    rw [pd_add (germ_const _ _) (germ_sum hd),pd_const,zero_add]
    unfold pd
    rw [partialDerivative_sum _ (fun j _ => (hd j).diff),Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDerivative_mul (hs.pdiff j).diff (hs.pdiff j).diff]
    change pd i (pd j (h n)) p * _ + _ * pd i (pd j (h n)) p = _
    rw [pd_comm hs i j]
    unfold sf der
    ring
  unfold der correctionLog damping
  rw [pd_mul (germ_const _ _) (ht.log hz),pd_const,hu,he]
  ring

theorem Frame.log_deriv (F : Frame R h A T) (i : I) :
    JL (center R) (der (correctionLog h) i) 0 ((0 - sqMat A) i)
      (-2 * contract T A i) := by
  have he (j : I) := (F.derivative j).mul (F.cubic i j) F.coeff
  have hh := (JL.fixed 0).sub (F.dampingLap.mul (JL.sum he) F.coeff)
  refine ⟨F.log.derivative i,?_⟩
  have hz := hh.congr (g:=der (correctionLog h) i)
    (F.smooth.mono fun n hn => hn.near.mono fun p hp => (correction_deriv hp i).symm)
  have hl := hz.ll
  have h0 (v : V₁) : d₁ 0 v = 0 := by simp [d₁]
  simp only [h0,mul_zero,zero_mul,add_zero,zero_add,Finset.sum_const_zero,one_mul,zero_sub] at hl
  unfold contract d₂
  have heq : -2 * (∑ j, d₁ (T i j) (A j)) = -(∑ j, 2 * d₁ (A j) (T i j)) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [d₁_comm (A j)]; ring
  rw [heq]
  exact hl

end JSPPenrose.AMOuter.Curvature
