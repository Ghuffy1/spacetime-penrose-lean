import JSPPenrose.ExhaustionProfileGraph
import JSPPenrose.PrincipalStatePositive
import JSPPenrose.NonlinearTestWeakHessian

/-! Local second weak derivatives for the linear positive divergence equation with continuous scalar source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


theorem linear_interior_hessian {R r : ℝ} (hr : 0 < r) (lt : r < R)
    {f : SpatialPoint → ℝ} {A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint}
    {s : SpatialPoint → ℝ}
    (cf : ∀ x ∈ closedBall (0:SpatialPoint) R, ContDiffAt ℝ 1 f x)
    (ca : ContDiffOn ℝ 1 A (closedBall (0:SpatialPoint) R))
    (cs : ContinuousOn s (closedBall (0:SpatialPoint) R))
    (pos : ∀ x ∈ closedBall (0:SpatialPoint) R, ∀ v : SpatialPoint, v ≠ 0 → 0 < inner ℝ (A x v) v)
    (eq : ∀ φ, IsTestFn (ball (0:SpatialPoint) R) φ →
      (∫ x in ball (0:SpatialPoint) R, inner ℝ (A x (_root_.gradient f x)) (_root_.gradient φ x)) =
        ∫ x in ball (0:SpatialPoint) R, s x * φ x) :
    ∃ H : SpatialIndex → SpatialIndex → L2D (ball (0:SpatialPoint) r),
      (∀ i, MemLp (partialD i f) 2 (volume.restrict (ball (0:SpatialPoint) r))) ∧
      ∀ i, HasWeakGradOn (ball (0:SpatialPoint) r) (partialD i f) (fun k => H i k) := by
  classical
  let K := closedBall (0:SpatialPoint) R
  let U := ball (0:SpatialPoint) R
  have hc : IsCompact K := isCompact_closedBall _ _
  have hn : K.Nonempty := ⟨0,mem_closedBall_self (hr.trans lt).le⟩
  obtain ⟨ell,hell,hpos⟩ := compact_state_ellipticity A K hc hn ca.continuousOn pos
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn ca.continuousOn
  have bpos : 0 ≤ B := (norm_nonneg _).trans (hB _ hn.choose_spec)
  obtain ⟨L,hL⟩ := ca.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hc
  let D := K.piecewise A (fun _ => 0)
  have md : Measurable D := ca.continuousOn.measurable_piecewise continuousOn_const hc.measurableSet
  have d (x) (hx : x ∈ K) : D x = A x := piecewise_eq_of_mem _ _ _ hx
  let q := fun x v => D x v
  have qm : Measurable (Function.uncurry q) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      ((md.comp measurable_fst).prodMk measurable_snd)
  have sm : MemLp s 2 (volume.restrict U) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet hc ball_subset_closedBall cs _
  obtain ⟨v,hv,val,der⟩ := graph_of_C1_on_ball cf
  refine exists_C1_representative_weak_hessian_of_nonlinear_test_equation 0 R r hr lt q qm
    ell B L hell bpos L.coe_nonneg (fun x _ => map_zero (D x)) ?_ ?_ ?_ v hv (sm.toLp s)
    ?_ f (fun x hx => (cf x (ball_subset_closedBall hx)).contDiffWithinAt) val.symm
  · intro x hx a b
    dsimp only [q]
    rw [d x hx,← map_sub]
    exact hpos _ hx _
  · intro x hx a b
    dsimp only [q]
    rw [d x hx,← map_sub]
    exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _))
  · intro x hx y hy a
    dsimp only [q]
    rw [d x hx,d y hy,← sub_apply]
    have hh := hL.dist_le_mul x hx y hy
    rw [dist_eq_norm,dist_eq_norm] at hh
    exact ((A x-A y).le_opNorm _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  intro φ hφ
  refine Eq.trans (integral_congr_ae ?_) ((eq φ hφ).trans (integral_congr_ae ?_))
  · filter_upwards [der,ae_restrict_mem isOpen_ball.measurableSet] with x hx hx'
    dsimp only [q]
    rw [hx,d x (ball_subset_closedBall hx')]
  filter_upwards [sm.coeFn_toLp] with x hx
  rw [hx]

end JSPPenrose.FixedProfileJet.ExhaustionData
