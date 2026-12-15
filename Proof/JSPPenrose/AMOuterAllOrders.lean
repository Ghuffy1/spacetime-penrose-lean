import JSPPenrose.AMOuterUniform

/-! Iteration on nested balls gives uniform bounds of every order on any compact subball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x : ℕ → SpatialPoint} {q k a b j : ℕ}
    {F G : Seq} {u v w : List I}

variable {T U : Set SpatialPoint} {r R R₀ c : ℝ}

theorem uniform_step (h : Admissible F (closedBall 0 R) c) (hc : 0 < c)
    (hr : 0 < r) (hs : r < R) (h1 : R ≤ 1)
    (hg : ∀ᶠ n in atTop, ∀ y ∈ closedBall 0 R, Germ (F n) y)
    (hu : Uniform F (q+2) (closedBall 0 R)) :
    Uniform F (q+3) (closedBall 0 r) := by
  intro w hw
  have ht := closedBall_subset_closedBall (x:=(0 : SpatialPoint)) hs.le
  by_cases hd : w.length ≤ q+2
  · exact hu.small ht w hd
  obtain ⟨a,ha⟩ := part_der (w:=w) (k:=q+2) (by omega)
  obtain ⟨M,hM,hden⟩ := hu.bound_energy
  obtain ⟨K,hK,hb⟩ := ratio_bound h hc (hr.trans hs) h1 hg hu hden
  have hδ := sub_pos.mpr (pow_lt_pow_left₀ hs hr.le two_ne_zero)
  let δ := R^2-r^2
  refine ⟨Real.sqrt (K*M / δ^2),Real.sqrt_nonneg _,?_⟩
  filter_upwards [hden,hb] with n hn hb' y hy
  have hd' := hn _ (ht hy)
  have hi := (div_le_iff₀ (zero_lt_one.trans_le hd')).mp (hb' _ (ht hy))
  have he : δ ≤ cutoff R y := by
    rw [mem_closedBall,dist_zero_right] at hy
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) _
  rw [ha,← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (pow_pos hδ 2),mul_comm]
  refine (mul_le_mul (pow_le_pow_left₀ hδ.le he 2) (le_energy _ _ _)
    (sq_nonneg _) (sq_nonneg _)).trans (hi.trans ?_)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (energy_nn _ _)) hK

theorem all_orders (h : Admissible F (ball 0 R₀) c) (hc : 0 < c) (h1 : R₀ ≤ 1)
    (hg : ∀ᶠ n in atTop, ∀ y ∈ ball 0 R₀, Germ (F n) y)
    (hu : Uniform F 2 (ball 0 R₀)) (hr : 0 < r) (hs : r < R₀)
    (k : ℕ) : Uniform F k (closedBall 0 r) := by
  have hall (j : ℕ) : ∀ R > 0, R < R₀ → Uniform F (j+2) (closedBall 0 R) := by
    induction j with
    | zero =>
      intro R _ hR
      exact hu.small (closedBall_subset_ball hR)
    | succ j ih =>
      intro R hR hS
      obtain ⟨R',hR',hS'⟩ := exists_between hS
      have ht := closedBall_subset_ball (x:=(0 : SpatialPoint)) hS'
      exact uniform_step (F:=F) (q:=j) (fun hφ ht' => h hφ (ht'.mono fun _ hn => ht hn))
        hc hR hR' (hS'.le.trans h1) (hg.mono fun _ hn y hy => hn y (ht hy))
        (ih R' (hR.trans hR') hS')
  exact fun w hw => hall k r hr hs w (by omega)

end Higher

end JSPPenrose.AMOuter.Curvature
