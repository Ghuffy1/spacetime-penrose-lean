import JSPPenrose.PhysicalTraceObstruction

/-! A test violating a support bound gives a strict expansion barrier on a whole closed coordinate ball. -/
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


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

structure ExpansionBarrier (data : SmoothInitialData M) (s b : ℝ) where
  c : SmoothCoordinateChart M
  x : SpatialPoint
  r : ℝ
  φ : SpatialPoint → ℝ
  positive : 0 < r
  inside : closedBall x r ⊆ c.chart.target
  smooth : ∀ y ∈ closedBall x r, ContDiffAt ℝ 2 φ y
  regular : ∀ y ∈ closedBall x r, grad φ y ≠ 0
  lower : ∀ y ∈ closedBall x r, b < chartExpansion data c s φ y

theorem barrier_of_violation (h : ¬ ExpansionBound data s k D) :
    ∃ b > k, ∃ B : ExpansionBarrier data s b,
      B.c.chart.symm B.x ∈ D ∧ ∃ a < B.φ B.x,
        ∀ z ∈ sphere B.x B.r, B.c.chart.symm z ∈ D → B.φ z < a := by
  unfold ExpansionBound at h
  push Not at h
  obtain ⟨c,x,hx,hd,φ,hφ,hv,hz,hsep,hlarge⟩ := h
  let f := strictTest φ x
  have hf : ContDiffAt ℝ 2 f x := strictTest_reg hφ
  obtain ⟨hg,hh⟩ := strictTest_jets (c.metricInCoordinates data) hφ
  have hv' : grad f x ≠ 0 := hg.trans_ne hv
  have h' : k < chartExpansion data c s f x := by
    unfold chartExpansion levelTest f
    rwa [hg,hh]
  obtain ⟨b,hb,he⟩ := exists_between h'
  have ev : ∀ᶠ z in 𝓝 x, z ∈ c.chart.target ∧ ContDiffAt ℝ 2 f z ∧ grad f z ≠ 0 ∧
      b < chartExpansion data c s f z ∧ (c.chart.symm z ∈ D → φ z ≤ 0) := by
    filter_upwards [c.chart.open_target.mem_nhds hx,hf.eventually (by norm_num),
      (test_gradient_continuous hf).eventually_ne hv',
      (chartExpansion_continuous data hx hf hv' s).eventually_const_lt he,hsep] with z h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  obtain ⟨R,hR,hc⟩ := Metric.mem_nhds_iff.mp ev
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hB := closedBall_subset_ball (half_lt_self hR) |>.trans hc
  let B : ExpansionBarrier data s b :=
    ⟨c,x,r,f,hr,fun _ h => (hB h).1,fun _ h => (hB h).2.1,fun _ h => (hB h).2.2.1,
      fun _ h => (hB h).2.2.2.1⟩
  have hpos : 0 < r^2*r^2 := by positivity
  refine ⟨b,hb,B,hd,-(r^2*r^2)/2,?_,?_⟩
  · change _ < strictTest φ x x
    rw [strictTest_at,hz]
    linarith only [hpos]
  · intro z hzh hp
    have he : ‖z-x‖ = r := (dist_eq_norm z x).symm.trans (mem_sphere.mp hzh)
    have hn := (hB (sphere_subset_closedBall hzh)).2.2.2.2 hp
    change strictTest φ x z < _
    rw [strictTest,he]
    linarith only [hpos,hn]

end JSPPenrose.FixedProfileJet.ExhaustionData
