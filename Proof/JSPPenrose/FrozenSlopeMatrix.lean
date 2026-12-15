import JSPPenrose.ShiftEnergyMorrey
import JSPPenrose.StrongMonotoneDerivative

/-! Convert a symmetric flux derivative into the constant matrix used by the weak comparison argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

theorem flux_matrix_entries (A : SpatialPoint →L[ℝ] SpatialPoint) :
    ∃ M : CovariantTensor, Elliptic.matrixCLM M = A ∧ ∀ i j, |M i j| ≤ ‖A‖ := by
  let e := Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)
  let M := e.symm A
  have he : Elliptic.matrixCLM M = A := e.apply_symm_apply A
  refine ⟨M,he,?_⟩
  intro i j
  let v := EuclideanSpace.single j (1:ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hentry : (A v) i = M i j := by
    rw [← he,Elliptic.matrixCLM_apply]
    simp [v,EuclideanSpace.single,PiLp.single_apply]
  rw [← hentry,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans ((A.le_opNorm v).trans_eq (by rw [hv,mul_one]))

theorem slope_residual (J : SpatialPoint → SpatialPoint) (A : SpatialPoint →L[ℝ] SpatialPoint)
    (v w p : SpatialPoint) (a δ : ℝ) (hv : v ∈ ball p a) (hw : w ∈ ball p a)
    (diff : ∀ z ∈ ball p a, DifferentiableAt ℝ J z)
    (close : ∀ z ∈ ball p a, ‖fderiv ℝ J z - A‖ ≤ δ) :
    ‖J v - J w - A (v-w)‖ ≤ δ * ‖v-w‖ := by
  exact (convex_ball p a).norm_image_sub_le_of_norm_fderiv_le' diff close hw hv

variable {p : SpatialPoint} {R ell mb sp S P : ℝ}
    {u : SpatialPoint → ℝ} {J : SpatialPoint → SpatialPoint → SpatialPoint}

theorem ChartFluxEquation.tangent (E : ChartFluxEquation p R ell mb sp S P u J)
    (hm : 0 ≤ mb) {c : SpatialPoint} {r δ ρ : ℝ} (hc : c ∈ ball p R)
    (diff : ∀ x ∈ ball c r, ∀ v, DifferentiableAt ℝ (J x) v)
    (self : (fderiv ℝ (J c) (gradient u c) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (slope : ∀ x ∈ ball c r, gradient u x ∈ ball (gradient u c) ρ)
    (close : ∀ x ∈ ball c r, ∀ v ∈ ball (gradient u c) ρ,
      ‖fderiv ℝ (J x) v - fderiv ℝ (J c) (gradient u c)‖ ≤ δ) (hr : 0 < r) :
    SlopeTangentAt u J c r ell mb δ := by
  let A := fderiv ℝ (J c) (gradient u c)
  have hlip : LipschitzWith (⟨mb,hm⟩ : ℝ≥0) (J c) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [dist_eq_norm,NNReal.coe_mk] using! E.lipschitz _ (ball_subset_closedBall hc) v w
  have hn : ‖A‖ ≤ mb := norm_fderiv_le_of_lipschitz ℝ hlip
  obtain ⟨M,eq,entries⟩ := flux_matrix_entries A
  refine ⟨M,fun i j => (entries i j).trans hn,?_,?_,?_,?_⟩
  · rw [eq]
    exact JSPPenrose.HasFDerivAt.coercive_of_strongly_monotone
      (diff c (mem_ball_self hr) _).hasFDerivAt ell (E.coercive _ (ball_subset_closedBall hc))
  · rw [eq]; exact hn
  · rw [eq]; exact self
  · intro x hx y hy
    rw [eq]
    exact slope_residual (J y) A _ _ _ _ _ (slope y hy) (slope x hx) (fun z _ => diff y hy z)
      (close y hy)

end JSPPenrose.CompactFlatHessian
