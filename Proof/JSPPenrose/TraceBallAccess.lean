import JSPPenrose.TraceRamp

/-! Approximation of a relaxed level inside a coordinate ball, with the ramp exactly zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {X : Type*} [TopologicalSpace X] {u : ℕ → X → ℝ} {k : ℝ}
  {Ω : Set X} {x : X}
variable {c : OpenPartialHomeomorph X SpatialPoint} {φ : SpatialPoint → ℝ}
  {y : SpatialPoint} {r : ℝ} {m : ℕ}

theorem ball_access (hy : y ∈ c.target) (h : c.symm y ∈ relaxedLevel u Ω k)
    (hr : 0 < r) (hφ : ContinuousAt φ y) (hz : φ y = 0) (m N : ℕ) :
    ∃ i ≥ N, ∃ p ∈ ball y r, c.symm p ∈ Ω ∧
      u i (c.symm p) ≤ k + slack m/2 ∧ -(min (1/2) (slack m)) < φ p := by
  have hv : (-(min (1/2) (slack m))) < φ y := by
    rw [hz]
    exact neg_neg_of_pos (lt_min (by norm_num) (slack_pos _))
  let V := ball y r ∩ φ ⁻¹' Ioi (-min (1/2) (slack m))
  have hV : V ∈ 𝓝 (c (c.symm y)) := by
    rw [c.right_inv hy]
    exact inter_mem (ball_mem_nhds _ hr) (hφ.preimage_mem_nhds (Ioi_mem_nhds hv))
  have hq := c.map_target hy
  have hU := inter_mem (c.open_source.mem_nhds hq) ((c.continuousAt hq).preimage_mem_nhds hV)
  obtain ⟨i,hi,p,⟨hp,hb,hv'⟩,hpΩ,hu⟩ := relaxedLevel_approx h
    (lt_add_of_pos_right k (half_pos (slack_pos m))) hU N
  exact ⟨i,hi,c p,hb,by rwa [c.left_inv hp],by rwa [c.left_inv hp],hv'⟩

end JSPPenrose.FixedProfileJet.Exterior
