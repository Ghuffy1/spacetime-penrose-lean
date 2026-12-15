import JSPPenrose.PrincipalUniformBounds
import JSPPenrose.ScalarGradientHolder

/-! Uniform control of the finite-dimensional flux state on convex interior regions of any fixed coordinate chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseStateHolderMeas : MeasurableSpace M := borel M
local instance ResponseStateHolderBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian

theorem flux_state_holder {V : Set SpatialPoint} {H : ℝ} {K α : ℝ≥0}
    (cv : Convex ℝ V) (diam : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ 1) (hH : 0 ≤ H) (ha : α ≤ 1)
    {f z : SpatialPoint → ℝ} (hd : ∀ x ∈ V, DifferentiableAt ℝ z x)
    (hz : ∀ x ∈ V, ‖_root_.gradient z x‖ ≤ H)
    (hf : HolderOnWith K α (_root_.gradient f) V) :
    HolderOnWith (1 + H.toNNReal + K) α (fieldFluxState f z) V := by
  have hb (x : SpatialPoint) (hx : x ∈ V) : ‖fderiv ℝ z x‖ ≤ H := by
    simpa only [_root_.gradient,LinearIsometryEquiv.norm_map] using hz x hx
  have hh : 0 ≤ (1:ℝ) + H + K := by positivity
  have eq : 1 + H.toNNReal + K = ((1:ℝ) + H + K).toNNReal := by
    ext
    simp only [NNReal.coe_add,NNReal.coe_one,Real.coe_toNNReal _ hh,Real.coe_toNNReal _ hH]
  rw [eq]
  apply holderOnWith_of_real_distance_bound _ hh _
  intro x hx y hy
  have sm : dist x y ≤ dist x y ^ (α:ℝ) := by
    convert Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (diam x hx y hy)
      α.coe_nonneg (show (α:ℝ) ≤ 1 from ha) using 1
    rw [Real.rpow_one]
  have hv : dist (z x) (z y) ≤ H * dist x y := by
    simpa only [dist_eq_norm] using cv.norm_image_sub_le_of_norm_fderiv_le hd hb hy hx
  have hpow : 0 ≤ dist x y ^ (α:ℝ) := by positivity
  rw [fieldFluxState,fieldFluxState,Prod.dist_eq,Prod.dist_eq]
  apply max_le
  · exact sm.trans (le_mul_of_one_le_left hpow (by linarith [K.coe_nonneg]))
  apply max_le
  · exact hv.trans (mul_le_mul (by linarith [K.coe_nonneg]) sm dist_nonneg hh)
  · rw [dist_eq_norm,← norm_gradient_sub_eq_norm_fderiv_sub,← dist_eq_norm]
    exact (hf.dist_le hx hy).trans (mul_le_mul_of_nonneg_right (by linarith) hpow)

variable [ConnectedSpace M]

def responseMatrix (e : SmoothCoordinateChart M) (s : ℝ) (Z : A.Input) : TensorField :=
  e.weightedPrincipal data
    (IntrinsicFixedProfileSecondMap.principalTensor data Z.val.val (A.scalar s Z).val A.n A.positive)
    (IntrinsicFixedProfileSecondMap.conformalWeight data Z.val.val (A.scalar s Z).val A.n A.positive)

theorem response_matrix_bounds (B : ℝ) (hb : 0 ≤ B) (e : SmoothCoordinateChart M)
    {p : SpatialPoint} {R : ℝ} (hr : 0 < R) (hr1 : 2*R ≤ 1)
    (ht : closedBall p R ⊆ e.chart.target) {V : Set SpatialPoint}
    (cv : Convex ℝ V) (hs : V ⊆ ball p R) (hi : ∀ x ∈ V, e.chart.symm x ∈ interior A.cut) :
    ∃ ell > (0:ℝ), ∃ M ≥ (0:ℝ), ∃ K α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
      ∀ s : ℝ, ∀ Z : A.Input, ‖Z‖ ≤ B → ChartMatrixBounds V (A.responseMatrix e s Z) ell M K α := by
  obtain ⟨C,α,hα,one,hold⟩ := A.scalar_gradient_holder B hb e ht
  obtain ⟨H,hH,grad⟩ := A.response_gradients B hb e (isCompact_closedBall _ _) ht
  let P := fun u => (secondFluxStateMaps e data A.n A.positive u).1
  let st (i : A.BoundedInput B) :=
    fieldFluxState (A.scalarFamily B i ∘ e.chart.symm) (i.val.2.val.val ∘ e.chart.symm)
  have sub := hs.trans ball_subset_closedBall
  have bound (i : A.BoundedInput B) (x : SpatialPoint) (hx : x ∈ V) :
      (st i x).1 ∈ closedBall p R ∧ |(st i x).2.1| ≤ H ∧ ‖(st i x).2.2‖ ≤ H := by
    obtain ⟨h₁,h₂,_⟩ := grad i.val.1 i.val.2 i.property x (sub hx) (hi x hx)
    refine ⟨sub hx,h₁,?_⟩
    simp only [_root_.gradient,LinearIsometryEquiv.norm_map] at h₂
    exact h₂
  have diam (x : SpatialPoint) (hx : x ∈ V) (y : SpatialPoint) (hy : y ∈ V) : dist x y ≤ 1 := by
    have d := dist_triangle x p y
    rw [dist_comm p y] at d
    linarith only [d,hr1,mem_ball.mp (hs hx),mem_ball.mp (hs hy)]
  have holder (i : A.BoundedInput B) : HolderOnWith (1+H.toNNReal+C) α (st i) V := by
    apply flux_state_holder cv diam hH.le one
    · intro x hx
      exact (e.scalar_contDiffAt_of_contMDiffAt_one _ (ht (sub hx))
        (i.val.2.val.regular.contMDiffAt (mem_interior_iff_mem_nhds.mp (hi x hx)))).differentiableAt one_ne_zero
    · exact fun x hx => (grad i.val.1 i.val.2 i.property x (sub hx) (hi x hx)).2.2
    · exact (hold i.val.1 i.val.2 i.property).mono fun x hx => ⟨hs hx,hi x hx⟩
  obtain ⟨ell,he,M₀,hm,L,m⟩ := chart_states_uniform e data A.n A.positive hr.le hH.le ht st bound holder
  refine ⟨ell,he,M₀,hm,L,α,hα,one,?_⟩
  intro s Z hZ
  let i : A.BoundedInput B := ⟨(s,Z),hZ⟩
  have same (x : SpatialPoint) (hx : x ∈ V) : A.responseMatrix e s Z x = P (st i x) :=
    weighted_principal_as_state e data Z.val.val (A.scalar s Z).val A.n A.positive (ht (sub hx))
      (((A.scalar s Z).regular.contMDiffAt
        (mem_interior_iff_mem_nhds.mp (hi x hx))).mdifferentiableAt one_ne_zero)
  have mi : ChartMatrixBounds V (P ∘ st i) ell M₀ L α := m i
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx; rw [same x hx]; exact mi.entries x hx
  · intro x hx; rw [same x hx]; exact mi.coercive x hx
  · intro x hx; rw [same x hx]; exact mi.norm x hx
  · intro x hx; rw [same x hx]; exact mi.symmetric x hx
  · intro x hx y hy
    simp only [same x hx,same y hy]
    exact mi.holder x hx y hy

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
