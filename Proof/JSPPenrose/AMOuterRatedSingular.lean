import JSPPenrose.AMOuterRatedChain

/-! The small viscosity compensates all differentiated inverse powers of the angle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x : ℕ → SpatialPoint} {q k a b j : ℕ}
    {F G : Seq} {u v w : List I}

variable {ν : ℕ → ℝ} {d : ℝ}

theorem reciprocal_power_derivative (t : ℝ) (j : ℕ) (hd : d ≠ 0) :
    HasDerivAt (fun z : ℝ => t / z^j)
      (-(j:ℝ) * (t / d^(j+1))) d := by
  have h := ((hasDerivAt_inv hd).pow j).const_mul t
  simp only [inv_pow] at h
  rw [show (fun z : ℝ => t / z^j) = (fun z => t * (z^j)⁻¹) by
    funext; rw [div_eq_mul_inv]]
  convert h using 1
  · ext x; simp
  cases j with
  | zero => norm_num
  | succ j =>
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

theorem Rated.quotient (h : Rated S x (q+1) k F)
    (hd : ∀ᶠ n in atTop, F n (x n) ≠ 0)
    (hb : ∀ j : ℕ, Weight S 0 (fun n => ν n / F n (x n)^j)) (j : ℕ) :
    Rated S x (q+1) k (fun n z => ν n / F n z ^ j) := by
  have hs (m : ℕ) : Regular x (fun n z => ν n / F n z ^ m) := by
    filter_upwards [h.reg,hd] with n hn hz
    filter_upwards [hn,hn.nonzero hz] with y hy hy'
    exact contDiffAt_const.div (hy.pow m) (pow_ne_zero m hy')
  induction k generalizing j with
  | zero => exact Rated.zero (hs j) (hb j)
  | succ k ih =>
    refine Rated.build (hs j) (hb j) ?_
    intro i
    have ht := (ih (h.restrict le_rfl (Nat.le_succ k)) (j+1)).restrict
      (Nat.le_succ q) le_rfl
    refine (((Rated.fixed _ _ _ _ (-(j:ℝ))).mul ht).mul (h.pdiff i)).congr ?_
    filter_upwards [h.reg,hd] with n hn hz
    filter_upwards [hn.near,hn.nonzero hz] with y hy hy'
    exact (pd_unary hy (reciprocal_power_derivative _ _ hy') i).symm

theorem Rated.inv (h : Rated S x (q+1) k F) (hd : 0 < d)
    (hb : ∀ᶠ n in atTop, d ≤ F n (x n)) :
    Rated S x (q+1) k (fun n z => (F n z)⁻¹) := by
  have ha (j : ℕ) : Weight S 0 (fun n => 1 / F n (x n)^j) := by
    refine bounded S (K:=1/d^j) ?_
    filter_upwards [hb] with n hn
    have := hd.trans_le hn
    rw [abs_of_pos (by positivity : 0 < 1 / F n (x n)^j)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hd.le hn _)
  have ht := h.quotient (ν:=fun _ => 1) (hb.mono fun _ hn => (hd.trans_le hn).ne') ha 1
  simpa only [pow_one,one_div] using ht

theorem Rated.sqrt (h : Rated S x (q+1) k F) (hd : 0 < d)
    (hb : ∀ᶠ n in atTop, d ≤ F n (x n)) :
    Rated S x (q+1) k (fun n z => Real.sqrt (F n z)) := by
  have hpos := hb.mono fun _ hn => (hd.trans_le hn).ne'
  have hs : Regular x (fun n z => Real.sqrt (F n z)) := by
    filter_upwards [h.reg,hpos] with n hn hz
    exact (hn.and (hn.nonzero hz)).mono fun _ hy => hy.1.sqrt hy.2
  obtain ⟨C,hC,hC'⟩ := h.value.bound
  have hu : Weight S 0 (fun n => Real.sqrt (F n (x n))) := by
    refine bounded S (K:=Real.sqrt C) ?_
    filter_upwards [hC'] with n hn
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans hn)
  induction k with
  | zero => exact Rated.zero hs hu
  | succ k ih =>
    refine Rated.build hs hu ?_
    intro i
    have ht := ih (h.restrict le_rfl (Nat.le_succ k))
    have hi := ((Rated.fixed S x (q+1) k 2).mul ht).inv
      (show 0 < 2*Real.sqrt d by positivity)
      (hb.mono fun _ hn => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (by norm_num))
    refine ((hi.restrict (Nat.le_succ q) le_rfl).mul (h.pdiff i)).congr ?_
    filter_upwards [h.reg,hpos] with n hn hz
    filter_upwards [hn.near,hn.nonzero hz] with y hy hy'
    rw [pd_unary hy (Real.hasDerivAt_sqrt hy'),one_div]

end Higher

end JSPPenrose.AMOuter.Curvature
