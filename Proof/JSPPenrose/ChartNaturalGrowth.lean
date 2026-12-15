import JSPPenrose.CoordinateCovariantHessian
import JSPPenrose.ResponseLoadBounds
import JSPPenrose.CutHessianMass

/-! Convert the intrinsic squared Hessian to coordinate derivatives on a compact part of a chart. This includes the Christoffel term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ChartNaturalGrowthMeas : MeasurableSpace M := borel M
local instance ChartNaturalGrowthBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian
open scoped Matrix.Norms.Elementwise

theorem hessian_square_swap (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    hessianSquare f x = weakHessianSquare (classicalSecond f) x := by
  unfold hessianSquare weakHessianSquare classicalSecond
  rw [Finset.sum_comm]

omit [T2Space M] in
theorem compact_chart_hessian_growth (d : SmoothInitialData M) (e : SmoothCoordinateChart M)
    {D : Set SpatialPoint} (hc : IsCompact D) (ht : D ⊆ e.chart.target)
    (L : ℝ) (hl : 0 ≤ L) :
    ∃ H > (0:ℝ), ∀ F : M → ℝ, ∀ x ∈ D,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (e.chart.symm x) →
      d.tangentNorm (e.chart.symm x) (d.gradient F (e.chart.symm x)) ≤ L →
      1 + d.intrinsicTensorNormSq (d.hessianTensor F) (e.chart.symm x) ≤
        H * (1 + weakHessianSquare (classicalSecond (F ∘ e.chart.symm)) x) := by
  have cont : ContinuousOn (e.metricInCoordinates d) D := fun x hx =>
    (e.metricInCoordinates_contDiffAt d (ht hx)).continuousAt.continuousWithinAt
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn cont
  let t := max 0 b
  have h0 : 0 ≤ t := le_max_left _ _
  obtain ⟨K,hK,estimate⟩ := e.exists_compact_intrinsicHessianNormSq_bound d D hc ht
  let G := 3*t*L^2
  have hg : 0 ≤ G := by dsimp only [G]; positivity
  refine ⟨1 + K * (1+G),by positivity,?_⟩
  intro F x hx reg bound
  have diag (i : SpatialIndex) : e.metricInCoordinates d x i i ≤ t := by
    have m := (Matrix.norm_le_iff h0).mp ((hb x hx).trans (le_max_right _ _)) i i
    rw [Real.norm_eq_abs] at m
    exact (le_abs_self _).trans m
  have grad := e.coordinate_gradient_norm_sq_le d F (ht hx) (reg.mdifferentiableAt (by norm_num))
    t h0 diag
  have sq := (sq_le_sq₀ (d.tangentNorm_nonneg _ _) hl).mpr bound
  have grad' : ‖_root_.gradient (F ∘ e.chart.symm) x‖^2 ≤ G :=
    grad.trans (mul_le_mul_of_nonneg_left sq (by positivity))
  have H := estimate F x hx reg
  rw [hessian_square_swap] at H
  let Q := weakHessianSquare (classicalSecond (F ∘ e.chart.symm)) x
  have hn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b' := H.trans (mul_le_mul_of_nonneg_left (add_le_add_right grad' Q) hK.le)
  change 1 + _ ≤ (1 + K * (1+G)) * (1+Q)
  nlinarith only [b',hn,hK,mul_nonneg (mul_nonneg hK.le hg) hn]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
