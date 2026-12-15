import JSPPenrose.CorrectedGraphHolder
import JSPPenrose.CorrectMassGraph

/-! Uniform local Hölder estimates on first derivatives for a family of weak linear equations with signed Morrey densities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open FixedProfileJet.PreparedHolderProblem

theorem ChartMatrixBounds.mono {V U : Set SpatialPoint} {A : TensorField}
    {ell M : ℝ} {K α : ℝ≥0} (mat : ChartMatrixBounds U A ell M K α) (sub : V ⊆ U) :
    ChartMatrixBounds V A ell M K α :=
  ⟨fun x hx => mat.entries x (sub hx), fun x hx => mat.coercive x (sub hx),
    fun x hx => mat.norm x (sub hx), fun x hx => mat.symmetric x (sub hx), mat.holder.mono sub⟩

theorem WeakMassGraph.family {I : Type*} {p : SpatialPoint} {R ell M H W : ℝ}
    {K α : ℝ≥0} (hr : 0 < R) (hr1 : R ≤ 1)
    (he : 0 < ell) (hm : 0 ≤ M) (ha : 0 < α) (hw : 0 ≤ W)
    (u : I → SpatialPoint → ℝ) (A : I → TensorField) (g : I → SpatialPoint → ℝ)
    (mat : ∀ i, ChartMatrixBounds (ball p R) (A i) ell M K α)
    (mass : ∀ i, LocalMassControl (g i) R W)
    (sol : ∀ i, Nonempty (WeakMassGraph (ball p R) (u i) (A i) (g i) H)) :
    CommonChartJet u p R := by
  obtain ⟨r,hr',hrR,hr1',F,β,hb,correct⟩ :=
    WeakMassGraph.correct (center := p) (H := H) hr hr1 hw
  obtain ⟨a,h₁,h₂,rest⟩ := CorrectedGraph.family hr' hr1' he hm ha hb u A
    (fun i => (mat i).mono (ball_subset_ball hrR.le))
    (fun i => Classical.choice (correct _ _ _ (Classical.choice (sol i)) (mass i)))
  exact ⟨a,h₁,h₂.trans hrR,rest⟩

end JSPPenrose.CompactFlatHessian
