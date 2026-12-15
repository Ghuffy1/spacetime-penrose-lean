import JSPPenrose.AMOuterFields
import JSPPenrose.CountableScalarCompactness

/-! Uniform compactness of the full Cartesian partial derivative table. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x : ℕ → SpatialPoint} {q k a b j : ℕ}
    {F G : Seq} {u v w : List I}

variable {T U : Set SpatialPoint} {φ : ℕ → ℕ} {R : ℝ}

def dual (v : V₁) : SpatialPoint →L[ℝ] ℝ :=
  ∑ i, v i • EuclideanSpace.proj (𝕜:=ℝ) i

theorem dual_apply (v : V₁) (x : SpatialPoint) : dual v x = ∑ i, v i * x i := by
  simp [dual]

theorem dual_pd (f : Field) (p : SpatialPoint) : fderiv ℝ f p = dual (grad f p) := by
  ext y
  rw [dual_apply, fderiv_apply]; rfl

theorem dual_le (a b : V₁) : ‖dual a - dual b‖ ≤ ∑ i, |a i - b i| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro y
  rw [_root_.sub_apply,dual_apply,dual_apply,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (abs_nonneg _)

theorem dual_norm (a : V₁) : ‖dual a‖ ≤ ∑ i, |a i| := by
  simpa [show dual 0 = 0 by simp [dual]] using dual_le a 0

theorem uniform_lipschitz (h : ∀ k, Uniform F k (closedBall 0 R))
    (hg : ∀ n, ∀ y ∈ closedBall 0 R, Germ (F n) y) (w : List I) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ y ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R,
      dist (part w (F n) z) (part w (F n) y) ≤ K * dist z y := by
  choose C hC hb using fun i : I =>
    h (w.length+1) (w ++ [i]) (by simp)
  refine ⟨(∑ i, C i)+1,add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hC i) one_pos,?_⟩
  filter_upwards [eventually_all.mpr hb] with n hn y hy z hz
  rw [dist_eq_norm,dist_eq_norm]
  apply (convex_closedBall (0 : SpatialPoint) R).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (part_germ w (hg n t ht)).diff) _ hy hz
  intro t ht
  rw [dual_pd]
  refine (dual_norm _).trans ((Finset.sum_le_sum ?_).trans (le_add_of_nonneg_right zero_le_one))
  intro i _
  have hu := hn i t ht
  rw [part_append] at hu
  exact hu

theorem uniform_convergence (h : ∀ k, Uniform F k (closedBall 0 R))
    (hg : ∀ n, ∀ y ∈ closedBall 0 R, Germ (F n) y) :
    ∃ L : List I → Field, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ w : List I, TendstoUniformlyOn
        (fun n => part w (F (φ n))) (L w) atTop (closedBall 0 R) := by
  classical
  let T := closedBall (0 : SpatialPoint) R
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  choose C hC hb using fun w : List I => h w.length w le_rfl
  choose K hK hl using uniform_lipschitz h hg
  choose N hN using fun w => eventually_atTop.1 ((hb w).and (hl w))
  let G (n : ℕ) (w : List I) (z : T) := if N w ≤ n then part w (F n) z else 0
  have hc (n : ℕ) (w : List I) : Continuous (G n w) := by
    by_cases hn : N w ≤ n
    · have hh : ContinuousOn (part w (F n)) T := fun y hy =>
        (part_germ w (hg n y hy)).smooth.continuousAt.continuousWithinAt
      simpa only [G,ite_eq_left hn] using! hh.domRestrict
    · simp [G,hn,continuous_const]
  have he (w : List I) : Equicontinuous (fun n => G n w) := by
    intro z
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    filter_upwards [ball_mem_nhds z (div_pos hε (hK w))] with y hy n
    by_cases hn : N w ≤ n
    · simp only [G,ite_eq_left hn]
      rw [mem_ball,lt_div_iff₀ (hK w),mul_comm] at hy
      rw [dist_comm]
      exact ((hN w n hn).2 z z.property y y.property).trans_lt hy
    · simpa [G,hn] using hε
  have hu (n : ℕ) (w : List I) (z : T) : ‖G n w z‖ ≤ C w := by
    by_cases hn : N w ≤ n
    · simpa only [G,ite_eq_left hn,Real.norm_eq_abs] using (hN w n hn).1 z z.property
    · simpa [G,hn] using hC w
  obtain ⟨L,_,φ,hφ,ht⟩ := exists_common_uniformly_convergent_subsequence
    (X:=fun _ => T) (V:=fun _ => ℝ) G hc he C hu
  let L' : List I → Field := fun w y => if hy : y ∈ T then L w ⟨y,hy⟩ else 0
  refine ⟨L',φ,hφ,fun w => Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (ht w) ε hε,
    hφ.tendsto_atTop.eventually (eventually_ge_atTop (N w))] with n hn hm y hy
  simpa only [G,L',ite_eq_left hm,dite_eq_left (show y ∈ T from hy)] using hn ⟨y,hy⟩

end Higher

end JSPPenrose.AMOuter.Curvature
