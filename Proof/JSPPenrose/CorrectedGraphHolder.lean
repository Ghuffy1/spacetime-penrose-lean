import JSPPenrose.WeakMassGraph

/-! Uniform C¹ estimates for bounded weak gradients with variable elliptic matrices and Hölder forcing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Campanato

def CommonChartJet {I : Type*} (u : I → SpatialPoint → ℝ) (p : SpatialPoint) (R : ℝ) : Prop :=
  ∃ r > (0:ℝ), r < R ∧ ∃ α > (0:ℝ), ∃ L ≥ (0:ℝ), ∀ i, ContDiffOn ℝ 1 (u i) (ball p r) ∧
    ∀ x ∈ ball p r, ∀ y ∈ ball p r,
      ‖fderiv ℝ (u i) y - fderiv ℝ (u i) x‖ ≤ L * dist y x ^ α

theorem CorrectedGraph.family {I : Type*} {p : SpatialPoint} {R ell M H : ℝ}
    {K α F β : ℝ≥0} (hr : 0 < R) (hr1 : 2*R ≤ 1)
    (he : 0 < ell) (hm : 0 ≤ M) (ha : 0 < α) (hb : 0 < β)
    (u : I → SpatialPoint → ℝ) (A : I → TensorField)
    (mat : ∀ i, ChartMatrixBounds (ball p R) (A i) ell M K α)
    (sol : ∀ i, CorrectedGraph (ball p R) (u i) (A i) H F β) :
    CommonChartJet u p R := by
  obtain ⟨r,hr',rfl⟩ : ∃ r > (0:ℝ), R = 2*r := ⟨R/2,by positivity,by ring⟩
  let V := ball p (2*r)
  let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let γ := min α β
  have hg : 0 < γ := lt_min ha hb
  have diam : ∀ x ∈ V, ∀ y ∈ V, edist x y ≤ (1:ℝ≥0∞) := by
    intro x hx y hy
    have hd : dist x y ≤ 1 := by
      have d := dist_triangle x p y
      rw [dist_comm p y] at d
      linarith only [d,hr1,mem_ball.mp hx,mem_ball.mp hy]
    simpa only [edist_dist, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hd
  have coeff (i : I) : HolderOnWith K γ (fun x => Elliptic.matrixCLM (A i x)) V := by
    simpa only [NNReal.one_rpow, mul_one] using
      HolderOnWith.of_le diam (mat i).holder (min_le_left α β)
  have force (i : I) : HolderOnWith F γ (sol i).field V := by
    simpa only [NNReal.one_rpow, mul_one] using
      HolderOnWith.of_le diam (sol i).holder (min_le_right α β)
  obtain ⟨s,hs,hs1,t,ht,ht1,a,ha',hst,b,hb',decay⟩ :=
    exists_uniform_spd_weak_gradient_geometric_excess p r hr'
      (fun i => (sol i).graph) (fun i => (sol i).mem) A (volume.real V * H^2) (by positivity)
      (fun i => (sol i).toBoundedWeakGraph.energy)
      (fun i => (sol i).flux) (fun i => (sol i).forcing) (fun i => (sol i).field)
      (fun i => (sol i).realizes) (fun i => (sol i).repr) (fun i => (sol i).eqn)
      ell M K F γ he hm K.coe_nonneg F.coe_nonneg hg
      (fun i x hx => ⟨(mat i).entries x hx,(mat i).coercive x hx,(mat i).norm x hx,(mat i).symmetric x hx⟩)
      (fun i _ hx _ hy => by simpa only [dist_eq_norm] using (coeff i).dist_le hx hy)
      (fun i _ hx _ hy => by simpa only [dist_eq_norm] using (force i).dist_le hx hy)
  let L := 2 * (Real.sqrt ((s ^ 3)⁻¹) * b / (1 - t)) / (s * (1 - s) * r) ^ a
  have sp : 0 < 1-s := sub_pos.mpr hs1
  refine ⟨(1-s)*r/2,by positivity,by nlinarith, a,ha',Real.toNNReal L,NNReal.coe_nonneg _,?_⟩
  intro i
  have hz := gradient_holder_of_graph_geometric_excess p r s t b a hr' hs hs1 ht ht1 hb' ha' hst
    (u i) (sol i).cont (sol i).graph (sol i).mem (sol i).value (decay i)
  refine ⟨hz.1,?_⟩
  intro x hx y hy
  have h := hz.2.dist_le hy hx
  rw [dist_eq_norm,norm_gradient_sub_eq_norm_fderiv_sub,Real.coe_toNNReal _ ha'.le] at h
  exact h

end JSPPenrose.CompactFlatHessian
