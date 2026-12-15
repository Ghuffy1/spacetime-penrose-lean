import JSPPenrose.SupportInnerTest
import JSPPenrose.SupportEnlargement

/-! Every regular interior test at the free boundary of the largest support region has expansion at least the threshold. -/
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

variable [T2Space M]

theorem supportRegion_inner_chart (hK : IsClosed K) (hy : y ∈ c.chart.target)
    (hi : K ∈ 𝓝 (c.chart.symm y)) (hb : c.chart.symm y ∈ frontier (supportRegion data s k K))
    (hφ : ContDiffAt ℝ 2 φ y) (hv : grad φ y ≠ 0)
    (hin : ∀ᶠ z in 𝓝 y, φ z ≤ φ y → c.chart.symm z ∈ supportRegion data s k K) :
    k ≤ chartExpansion data c s φ y := by
  by_contra! hlo
  let u := innerTest φ y
  obtain ⟨h₁,h₂,h₃⟩ := innerTest_jets (c.metricInCoordinates data) hφ
  have ht : chartExpansion data c s u y < k := by
    unfold chartExpansion levelTest u
    rwa [h₂,h₃]
  have hu : grad u y ≠ 0 := h₂.trans_ne hv
  have hev : ∀ᶠ z in 𝓝 y, z ∈ c.chart.target ∧ c.chart.symm z ∈ K ∧
      ContDiffAt ℝ 2 u z ∧ grad u z ≠ 0 ∧ chartExpansion data c s u z ≤ k ∧
      (φ z ≤ φ y → c.chart.symm z ∈ supportRegion data s k K) := by
    filter_upwards [c.chart.open_target.mem_nhds hy,
      (c.chart.continuousAt_symm hy).preimage_mem_nhds hi,
      h₁.eventually (by norm_num),(test_gradient_continuous h₁).eventually_ne hu,
      (chartExpansion_continuous data hy h₁ hu s).eventually_lt_const ht,hin]
      with z h₁' h₂' h₃' h₄ h₅ h₆
    exact ⟨h₁',h₂',h₃',h₄,h₅.le,h₆⟩
  obtain ⟨R,hR,hc⟩ := Metric.mem_nhds_iff.mp hev
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hB := closedBall_subset_ball (half_lt_self hR) |>.trans hc
  let a := φ y + r^2*r^2
  have ha : u y < a := by
    unfold u a
    rw [innerTest_eq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact lt_add_of_pos_right _ (by positivity)
  have hs : ∀ z ∈ sphere y r, u z ≤ a → c.chart.symm z ∈ supportRegion data s k K := by
    intro z hz h
    have he : ‖z-y‖ = r := (dist_eq_norm z y).symm.trans (mem_sphere.mp hz)
    apply (hB (sphere_subset_closedBall hz)).2.2.2.2.2
    unfold u a at h
    rw [innerTest_eq,he] at h
    exact le_of_add_le_add_right h
  obtain ⟨E,hE,hcl,hb',_,hne⟩ := enlarge_support (supportRegion_bound data s k K)
    (supportRegion_closed _ _ _ _) (supportRegion_subset _ _ _ hK) hr
    (fun _ h => (hB h).1) (fun _ h => (hB h).2.1) (fun _ h => (hB h).2.2.1)
    (fun _ h => (hB h).2.2.2.1) (fun _ h => (hB h).2.2.2.2.1) ha hs
  exact hb.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset hne (hb'.subset_region hcl hE)))

end JSPPenrose.FixedProfileJet.ExhaustionData
