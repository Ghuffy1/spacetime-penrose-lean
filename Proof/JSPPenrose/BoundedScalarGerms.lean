import JSPPenrose.CoordinateFirstGradients
import JSPPenrose.ScalarFamilyJet
import JSPPenrose.CutJetDifference
import JSPPenrose.SmoothHolderPullback

/-! A physical interior anchor controls the coordinate derivatives of all first-field extensions on one common neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance BoundedScalarGermsMeas : MeasurableSpace M := borel M
local instance BoundedScalarGermsBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian
variable [ConnectedSpace M]

theorem bounded_scalar_germs (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ A.cut) :
    ∃ a : SmoothCoordinateChart M, p ∈ a.chart.source ∧ ∃ r > (0:ℝ),
      ∃ V ≥ (0:ℝ), ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
      ∀ i : A.BoundedInput B, ∃ w : SpatialPoint → ℝ, ContDiffOn ℝ 1 w (ball (a.chart p) r) ∧
        EqOn (A.scalarFamily B i) (w ∘ a.chart) (a.representativeNeighborhood (ball (a.chart p) r) ∩ A.cut) ∧
        (∀ x ∈ closedBall (a.chart p) (r/2), ‖_root_.gradient w x‖ ≤ V) ∧
        HolderOnWith C α (_root_.gradient w) (closedBall (a.chart p) (r/2)) := by
  obtain ⟨a,ha,t,ht,β,hβ,K,hK,germ⟩ := A.scalar_family_jet B hb p hp
  let r := min 1 t
  have hr : 0 < r := lt_min zero_lt_one ht
  have r1 : r ≤ 1 := min_le_left _ _
  have rt : r ≤ t := min_le_right _ _
  let U := closedBall (a.chart p) (r/2)
  have sub : U ⊆ ball (a.chart p) t := closedBall_subset_ball (by linarith)
  have dense : p ∈ closure (interior A.cut) := by rwa [A.denseInterior]
  obtain ⟨y,hy,hty,hc⟩ := _root_.mem_closure_iff.mp (chart_mem_closure_interior A.cut a p ha dense)
    (ball (a.chart p) (r/2)) isOpen_ball (mem_ball_self (by positivity))
  obtain ⟨D,hD,bound⟩ := A.response_gradients B hb a (isCompact_singleton (x := y)) (singleton_subset_iff.mpr hty)
  let α := min β 1
  have he : 0 < α := lt_min hβ zero_lt_one
  have one : α ≤ 1 := min_le_right _ _
  have dist1 (x : SpatialPoint) (hx : x ∈ U) (z : SpatialPoint) (hz : z ∈ U) : dist x z ≤ 1 := by
    have d := dist_triangle x (a.chart p) z
    rw [dist_comm (a.chart p) z] at d
    linarith only [r1,d,mem_closedBall.mp hx,mem_closedBall.mp hz]
  refine ⟨a,ha,r,hr,K+D,by positivity,K.toNNReal,α.toNNReal,Real.toNNReal_pos.mpr he,
    by simpa using Real.toNNReal_mono one,?_⟩
  rintro i
  obtain ⟨w,hw,agree,hold⟩ := germ i
  have cmp (x : SpatialPoint) (hx : x ∈ U) (z : SpatialPoint) (hz : z ∈ U) :
      dist (_root_.gradient w x) (_root_.gradient w z) ≤ K * dist x z ^ α := by
    rw [dist_eq_norm,norm_gradient_sub_eq_norm_fderiv_sub]
    exact (hold z (sub hz) x (sub hx)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (dist1 x hx z hz) he.le (min_le_left _ _)) hK)
  refine ⟨w,hw.mono (ball_subset_ball rt),?_,?_,?_⟩
  · intro q hq
    exact agree ⟨⟨hq.1.1,by rw [mem_preimage]; exact ball_subset_ball rt hq.1.2⟩,hq.2⟩
  · have nb := a.chart.open_target.mem_nhds hty
    have ev : w =ᶠ[𝓝 y] A.scalarFamily B i ∘ a.chart.symm := by
      filter_upwards [nb,isOpen_ball.mem_nhds (sub (ball_subset_closedBall hy)),
        (a.chart.symm.continuousAt hty).preimage_mem_nhds (isOpen_interior.mem_nhds hc)] with z hz hzt hz'
      have h := agree (x := a.chart.symm z)
        ⟨⟨a.chart.map_target hz,by rw [mem_preimage,a.chart.right_inv hz]; exact hzt⟩,interior_subset hz'⟩
      simpa only [Function.comp_apply,a.chart.right_inv hz] using h.symm
    have anchor : ‖_root_.gradient w y‖ ≤ D := by
      unfold _root_.gradient
      rw [ev.fderiv_eq]
      exact (bound i.val.1 i.val.2 i.property y (mem_singleton y) hc).2.1
    intro x hx
    have yU : y ∈ U := ball_subset_closedBall hy
    have hdist := (cmp x hx y yU).trans (mul_le_of_le_one_right hK
      (Real.rpow_le_one dist_nonneg (dist1 x hx y yU) he.le))
    exact (norm_le_norm_sub_add _ (_root_.gradient w y)).trans (add_le_add
      (by rwa [← dist_eq_norm]) anchor)
  · apply holderOnWith_of_real_distance_bound K hK _
    simpa only [Real.coe_toNNReal _ he.le] using cmp

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
