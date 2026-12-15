import JSPPenrose.PhysicalTraceBall

/-! The signed expansion of every strict exterior test at a negative relaxed level is bounded by that level. -/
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

open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {x : ℕ → SpatialPoint}

variable (T : TraceFamily data) {s k : ℝ} {Ω : Set M}
  {c : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ} {y : SpatialPoint}


theorem TraceFamily.strict_support (hs : |s| = 1) (hΩ : IsOpen Ω)
    (hzero : ∀ i, ∀ p ∈ frontier Ω, T.u s i p = 0) (hk : k < 0)
    (hy : y ∈ c.chart.target) (h : c.chart.symm y ∈ relaxedLevel (T.u s) Ω k)
    (hφ : ContDiffAt ℝ 2 φ y) (hv : grad φ y ≠ 0) (hz : φ y = 0)
    (hsep : ∀ᶠ z in 𝓝 y, z ≠ y → c.chart.symm z ∈ relaxedLevel (T.u s) Ω k → φ z < 0) :
    chartExpansion data c s φ y ≤ k := by
  by_contra! hlarge
  obtain ⟨b,hkb,hb⟩ := exists_between (lt_min hlarge hk)
  have hb' := lt_min_iff.mp hb
  have hev : ∀ᶠ z in 𝓝 y, z ∈ c.chart.target ∧ ContDiffAt ℝ 2 φ z ∧ grad φ z ≠ 0 ∧
      φ z ≤ 1/2 ∧ b < chartExpansion data c s φ z ∧
        (z ≠ y → c.chart.symm z ∈ relaxedLevel (T.u s) Ω k → φ z < 0) := by
    filter_upwards [c.chart.open_target.mem_nhds hy,hφ.eventually (by norm_num),
      (test_gradient_continuous hφ).eventually_ne hv,
      hφ.continuousAt.eventually_lt_const (show φ y < 1/2 by rw [hz]; norm_num),
      (chartExpansion_continuous data hy hφ hv s).eventually_const_lt hb'.1,hsep]
      with z h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄.le,h₅,h₆⟩
  obtain ⟨r,hr,hc⟩ := Metric.mem_nhds_iff.mp hev
  have hr' := half_pos hr
  have hc' := closedBall_subset_ball (half_lt_self hr) |>.trans hc
  obtain ⟨z,hz,hb⟩ := T.ball_bound (c:=c) hs hΩ hzero h hr'
    (fun _ h => (hc' h).1) (fun _ h => (hc' h).2.1)
    (fun _ h => (hc' h).2.2.1) hz (fun _ h => (hc' h).2.2.2.1)
    (fun z h => (hc' (sphere_subset_closedBall h)).2.2.2.2.2
      (by intro e; rw [mem_sphere,e,dist_self] at h; exact hr'.ne h)) hkb hb'.2
  exact (hc' hz).2.2.2.2.1.not_ge hb

end JSPPenrose.FixedProfileJet.ExhaustionData
