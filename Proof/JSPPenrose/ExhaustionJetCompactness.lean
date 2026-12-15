import JSPPenrose.ExhaustionGradientHolder

/-! Convergence of values with eventual uniform first-jet control forces convergence of the derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise


structure ChartJetBound (f : SpatialPoint → ℝ) (R B H α : ℝ) : Prop where
  regular : ∀ y ∈ closedBall (0:SpatialPoint) R, ContDiffAt ℝ 1 f y
  value : ∀ y ∈ closedBall (0:SpatialPoint) R, |f y| ≤ B
  derivative : ∀ y ∈ closedBall (0:SpatialPoint) R, ‖fderiv ℝ f y‖ ≤ B
  holder : ∀ x ∈ closedBall (0:SpatialPoint) R, ∀ y ∈ closedBall (0:SpatialPoint) R,
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ H*dist x y^α

theorem derivative_subsequence {f : ℕ → SpatialPoint → ℝ} {g : SpatialPoint → ℝ}
    {R B H α : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hα : 0 < α)
    (pt : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (bd : ∀ᶠ n in atTop, ChartJetBound (f n) R B H α) :
    ContDiffOn ℝ 1 g (ball 0 R) ∧ ∃ φ : ℕ → ℕ,
      TendstoUniformlyOn (fun n => fderiv ℝ (f (φ n))) (fderiv ℝ g) atTop (ball 0 R) := by
  let V := closedBall (0:SpatialPoint) R
  let : CompactSpace V := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have cv : Convex ℝ V := convex_closedBall _ _
  have ne : (interior V).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hR)⟩
  have cl : closure (interior V) = V := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior ne]
    exact isClosed_closedBall.closure_eq
  have uniq := uniqueDiffOn_convex cv ne
  obtain ⟨N,hN⟩ := eventually_atTop.mp bd
  let w := fun n : ℕ => f (n+N)
  have tail (n : ℕ) : ChartJetBound (w n) R B H α := hN _ (Nat.le_add_left _ _)
  have hd (n : ℕ) (y : SpatialPoint) (hy : y ∈ V) :
      fderivWithin ℝ (w n) V y = fderiv ℝ (w n) y :=
    ((tail n).regular y hy |>.differentiableAt one_ne_zero).fderivWithin (uniq y hy)
  obtain ⟨u,regu,φ,inc,val,df⟩ := CompactC1Jet.exists_C1_subsequence_of_derivative_holder
    cv cl uniq w (fun n y hy => ((tail n).regular y hy).contDiffWithinAt)
    B H α hB hα (by
      intro n y hy
      rw [hd n y hy]
      exact ⟨(tail n).value y hy,(tail n).derivative y hy⟩) (by
      intro n y z hy hz
      rw [hd n y hy,hd n z hz,dist_eq_norm]
      exact (tail n).holder y hy z hz)
  let ψ := fun n => φ n + N
  have esc : Tendsto ψ atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) N) inc.tendsto_atTop
  have eq : EqOn g u V := fun y hy =>
    tendsto_nhds_unique ((pt y).comp esc) (val.tendsto_at hy)
  refine ⟨(regu.congr eq).mono ball_subset_closedBall,ψ,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp df ε he] with n hn
  intro y hy
  have hv : y ∈ V := ball_subset_closedBall hy
  have hvn : V ∈ 𝓝 y := mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall
  have heq : g =ᶠ[𝓝 y] u := eq.eventuallyEq_of_mem hvn
  specialize hn y hv
  rw [hd (φ n) y hv,fderivWithin_of_mem_nhds hvn] at hn
  rw [heq.fderiv_eq]
  exact hn

theorem derivative_limit {f : ℕ → SpatialPoint → ℝ} {g : SpatialPoint → ℝ}
    {R B H α : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hα : 0 < α)
    (pt : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (bd : ∀ᶠ n in atTop, ChartJetBound (f n) R B H α) :
    ContDiffOn ℝ 1 g (ball 0 R) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ g) atTop (ball 0 R) := by
  refine ⟨(derivative_subsequence hR hB hα pt bd).1,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε he
  by_contra hn
  obtain ⟨φ,hφ,bad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨ψ,hψ⟩ := (derivative_subsequence (f:=f ∘ φ) hR hB hα
    (fun y => (pt y).comp hφ) (hφ.eventually bd)).2
  obtain ⟨n,h⟩ := (Metric.tendstoUniformlyOn_iff.mp hψ ε he).exists
  exact bad (ψ n) h

end JSPPenrose.FixedProfileJet.ExhaustionData
