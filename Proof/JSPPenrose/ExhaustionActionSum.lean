import JSPPenrose.ExhaustionFluxPairing
import JSPPenrose.ExhaustionTestPullback

/-! Exact additivity for localizing a scalar test by a finite smooth partition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


variable {P}

omit [T2Space M] in
theorem gradient_sum {ι : Type*} [Fintype ι] (data : SmoothInitialData M)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target)
    (ψ : ι → M → ℝ) (hψ : ∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (ψ i)) :
    data.gradient (fun p => ∑ i, ψ i p) (c.chart.symm x) =
      ∑ i, data.gradient (ψ i) (c.chart.symm x) := by
  have h : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun p => ∑ i, ψ i p) :=
    contMDiff_finsetSum fun i _ => hψ i
  have hD (i : ι) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (ψ i ∘ c.chart.symm) x :=
    (pullback_regular c hx (k:=1) ((hψ i _).of_le (by simp))).differentiableAt one_ne_zero
  rw [gradient_in_chart c data _ hx ((h _).mdifferentiableAt (by simp))]
  simp_rw [fun i => gradient_in_chart c data (ψ i) hx ((hψ i _).mdifferentiableAt (by simp)),
    gradient_coordinate_apply]
  change (∑ k, partialDerivative k (fun y => ∑ i, (ψ i ∘ c.chart.symm) y) x • _) = _
  simp only [partialDerivative,fderiv_fun_sum hD,sum_apply,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem LocalLimit.action_sum (G : P.LocalLimit) {ι : Type*} [Fintype ι]
    (ψ : ι → M → ℝ) (hψ : ∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (ψ i)) (p : M) :
    G.action (fun q => ∑ i, ψ i q) p = ∑ i, G.action (ψ i) p := by
  obtain ⟨c,_,h0,back,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  rw [← back]
  simp only [LocalLimit.action,gradient_sum data c h0 ψ hψ,map_sum,Finset.mul_sum,
    Finset.sum_add_distrib]

end JSPPenrose.FixedProfileJet.ExhaustionData
