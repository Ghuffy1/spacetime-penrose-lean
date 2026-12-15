import JSPPenrose.AMOuterUniformJet

/-! Smoothness of the limit table and convergence of the first and second derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x : ℕ → SpatialPoint} {q k a b j : ℕ}
    {F G : Seq} {u v w : List I}

variable {T : Set SpatialPoint} {L : List I → Field} {g : Field}

def gradFrom (L : List I → Field) (w : List I) (z : SpatialPoint) : V₁ :=
  fun i => L (w ++ [i]) z

theorem uniform_first
    (h : ∀ w, TendstoUniformlyOn (fun n => part w (F n)) (L w) atTop T) (w : List I) :
    TendstoUniformlyOn (fun n => fderiv ℝ (part w (F n))) (fun z => dual (gradFrom L w z))
      atTop T := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hu (i : I) := Metric.tendstoUniformlyOn_iff.mp (h (w++[i])) (ε/4) (by positivity)
  filter_upwards [eventually_all.mpr hu] with n hn z hz
  rw [dual_pd,dist_eq_norm]
  apply (dual_le _ _).trans_lt
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => ?_ : ∀ i ∈ Finset.univ,
    |gradFrom L w z i - grad (part w (F n)) z i| ≤ ε/4)) ?_
  · have hi := hn i z hz
    rw [part_append,Real.dist_eq] at hi
    exact hi.le
  · simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith

theorem smooth_limit (ht : IsOpen T) (hg : ∀ n, ∀ y ∈ T, Germ (F n) y)
    (h : ∀ w, TendstoUniformlyOn (fun n => part w (F n)) (L w) atTop T) :
    ∀ y ∈ T, Germ (L []) y := by
  have hd (w : List I) (y : SpatialPoint) (hy : y ∈ T) :
      HasFDerivAt (L w) (dual (gradFrom L w y)) y :=
    hasFDerivAt_of_tendstoUniformlyOn ht (uniform_first h w)
      (fun n x hx => (part_germ w (hg n x hx)).diff.hasFDerivAt)
      (fun x hx => (h w).tendsto_at hx) hy
  have hh (k : ℕ) (w : List I) (y : SpatialPoint) (hy : y ∈ T) :
      ContDiffAt ℝ k (L w) y := by
    induction k generalizing w with
    | zero =>
      rw [Nat.cast_zero]
      exact contDiffAt_zero.mpr
        ⟨T,ht.mem_nhds hy,fun z hz => (hd w z hz).continuousAt.continuousWithinAt⟩
    | succ k ih =>
      rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun z => dual (gradFrom L w z),⟨T,ht.mem_nhds hy,hd w⟩,?_⟩
      exact ContDiffAt.sum fun i _ => (ih (w++[i])).smul contDiffAt_const
  intro y hy
  filter_upwards [ht.mem_nhds hy] with z hz
  exact contDiffAt_infty.mpr fun k => hh k [] z hz

theorem compact_limit {R : ℝ}
    (hg : ∀ n, ∀ y ∈ closedBall 0 R, Germ (F n) y)
    (h : ∀ k, Uniform F k (closedBall 0 R)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Field,
      (∀ y ∈ ball 0 R, Germ g y) ∧
      TendstoUniformlyOn (F ∘ φ) g atTop (closedBall 0 R) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F (φ n))) (fderiv ℝ g)
        atTop (ball 0 R) := by
  obtain ⟨L,φ,hφ,ht⟩ := uniform_convergence h hg
  have ht' : ∀ w, TendstoUniformlyOn
      (fun n => part w ((F ∘ φ) n)) (L w) atTop (ball 0 R) :=
    fun w => (ht w).mono ball_subset_closedBall
  have hg' (n : ℕ) (y : SpatialPoint) (hy : y ∈ ball 0 R) :=
    hg (φ n) y (ball_subset_closedBall hy)
  refine ⟨φ,hφ,L [],smooth_limit isOpen_ball hg' ht',ht [],?_⟩
  refine (uniform_first ht' []).congr_right (fun y hy => ?_)
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (uniform_first ht' [])
    (fun n z hz => (hg' n z hz).diff.hasFDerivAt)
    (fun z hz => (ht' []).tendsto_at hz) hy).fderiv.symm

end Higher

end JSPPenrose.AMOuter.Curvature
