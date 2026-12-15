import JSPPenrose.TraceReflectiveSide
import JSPPenrose.SupportChart

/-! Separating charts for a double give regular local sublevels on both sides of the seam. -/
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

variable {J : SheetReflection data}

theorem sublevel_of_strict (hy : y ∈ c.chart.target)
    (hφ : ContDiffAt ℝ 2 φ y) (hv : grad φ y ≠ 0)
    (he : ∀ᶠ z in 𝓝 y, φ z < 0 → c.chart.symm z ∈ closure Ω) :
    ∀ᶠ z in 𝓝 y, φ z ≤ 0 → c.chart.symm z ∈ closure Ω := by
  filter_upwards [he.eventually_nhds,c.chart.open_target.mem_nhds hy,
    (test_gradient_continuous hφ).eventually_ne hv] with z h₁ hz h₂ hl
  by_contra hnot
  have hh : IsLocalMin φ z := by
    filter_upwards [(c.chart.continuousAt_symm hz).preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hnot),h₁] with x hx h
    exact hl.trans (le_of_not_gt fun a => hx (h a))
  apply h₂
  funext i
  unfold grad partialD
  rw [hh.fderiv_eq_zero]
  rfl

theorem ReflectiveSide.seam (hΩ : ReflectiveSide J Ω)
    (hcover : ∀ p, p ∈ closure Ω ∨ J.map p ∈ closure Ω) (hp : p ∈ frontier Ω) :
    ∃ c : SmoothCoordinateChart M, ∃ y ∈ c.chart.target, c.chart.symm y = p ∧
      ∃ φ : SpatialPoint → ℝ, ContDiffAt ℝ 2 φ y ∧ grad φ y ≠ 0 ∧ φ y = 0 ∧
        ∀ᶠ z in 𝓝 y, (c.chart.symm z ∈ closure Ω ↔ φ z ≤ 0) ∧
          ((J.atlas c).chart.symm z ∈ closure Ω ↔ -φ z ≤ 0) := by
  obtain ⟨c,y,hy,he,φ,hφ,hv,hz,hs⟩ := hΩ.separates _ hp
  have hu : y ∈ (J.atlas c).chart.target := by rwa [J.atlas_target]
  have h₁ := sublevel_of_strict (Ω:=Ω) hy hφ hv (hs.mono fun z h ht =>
    (hcover _).resolve_right fun h' => ht.not_ge (h.2 h'))
  have hn : grad (fun z => -φ z) y ≠ 0 := by rw [dual_grad_neg]; exact neg_ne_zero.mpr hv
  have h₂ := sublevel_of_strict (Ω:=Ω) hu hφ.neg hn (by
    filter_upwards [hs] with z h ht
    rw [J.atlas_inverse]
    exact (hcover _).resolve_left fun h' => (neg_lt_zero.mp ht).not_ge (h.1 h'))
  refine ⟨c,y,hy,he,φ,hφ,hv,hz,?_⟩
  filter_upwards [hs,h₁,h₂] with z h h1 h2
  exact ⟨⟨h.1,h1⟩,⟨fun h' => neg_nonpos.mpr (h.2 (by rwa [← J.atlas_inverse])),h2⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
