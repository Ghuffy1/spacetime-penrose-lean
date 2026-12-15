import JSPPenrose.DriftDerivativeEstimate
import JSPPenrose.CoordinateFirstGradients

/-! Uniform natural growth for the divergence of the drift in the actual second equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseDriftGrowthMeas : MeasurableSpace M := borel M
local instance ResponseDriftGrowthBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian NonlinearEvans
open scoped Matrix.Norms.Elementwise
variable [ConnectedSpace M]

theorem response_divergence_growth (B : ℝ) (hb : 0 ≤ B)
    (e : SmoothCoordinateChart M) {D : Set SpatialPoint} (hc : IsCompact D) (ht : D ⊆ e.chart.target) :
    ∃ W > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
      ∀ x ∈ D, e.chart.symm x ∈ interior A.cut →
      |interiorDriftDivergence (e.weightedDrift data (A.responseDrift s Z)) x| ≤
        W * (1 + weakHessianSquare (classicalSecond ((A.scalar s Z).val ∘ e.chart.symm)) x) := by
  obtain ⟨H,hH,grad⟩ := A.response_gradients B hb e hc ht
  obtain ⟨L,hL,est⟩ := uniform_dataAt_flux_derivative e data A.n A.positive D hc ht H
  obtain ⟨C,hC,conv⟩ := exists_frobeniusHessian_derivative_bound
  let W := 1+H+(C:ℝ)
  have hw : 0 < W := by dsimp only [W]; positivity
  refine ⟨(1+3*L)*W,by positivity,?_⟩
  intro s hs Z hZ x hx hi
  let f := (A.scalar s Z).val ∘ e.chart.symm
  let z := Z.val.val ∘ e.chart.symm
  let P := secondFluxStateMaps e (dataAt data s) A.n A.positive ∘ fieldFluxState f z
  have hn := mem_interior_iff_mem_nhds.mp hi
  have hf : ContDiffAt ℝ 2 f x := e.scalar_contDiffAt_of_contMDiffAt_two _ (ht hx)
    ((A.solve_spec s (A.decode Z)).regular.contMDiffAt hn)
  have hz : ContDiffAt ℝ 1 z x := e.scalar_contDiffAt_of_contMDiffAt_one _ (ht hx)
    (Z.val.regular.contMDiffAt hn)
  have hp : DifferentiableAt ℝ P x :=
    (A.response_state_regular e s f z (ht hx) hf hz).differentiableAt one_ne_zero
  have hb' : |max (1-s) 0| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (sub_le_self _ hs.1) zero_le_one
  apply (divergence_of_state_bound P _ _ hb' x hp (A.response_drift_state_eventually e s Z (ht hx) hi)).trans
  obtain ⟨bz,bf,gz⟩ := grad s Z hZ x hx hi
  have dl := est s f z x hx bz bf hf (hz.differentiableAt one_ne_zero)
  have hd := conv f x hf
  let u := ‖frobeniusHessian f x‖
  have hn' : 0 ≤ (C:ℝ) := C.coe_nonneg
  have small : 1 + ‖_root_.gradient z x‖ + ‖iteratedFDeriv ℝ 2 f x‖ ≤ W * (1+u^2) := by
    apply (add_le_add (add_le_add le_rfl gz) hd).trans
    change 1+H+(C:ℝ)*u ≤ (1+H+(C:ℝ)) * (1+u^2)
    have hu : u ≤ 1 + u^2 := by nlinarith [sq_nonneg (u-1)]
    nlinarith only [mul_le_mul_of_nonneg_left hu hn',mul_nonneg (show 0 ≤ 1 + H by positivity) (sq_nonneg u)]
  rw [← hessian_square_swap,← norm_frobeniusHessian_sq]
  apply (mul_le_mul_of_nonneg_left (dl.trans (mul_le_mul_of_nonneg_left small hL)) (by norm_num : (0:ℝ) ≤ 3)).trans
  change 3*(L*(W*(1+u^2))) ≤ (1+3*L)*W*(1+u^2)
  linarith only [show 0 ≤ W*(1+u^2) by positivity]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
