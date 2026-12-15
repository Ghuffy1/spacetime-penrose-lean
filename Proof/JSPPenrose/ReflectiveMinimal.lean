import JSPPenrose.ReflectiveSeam

/-! The common face has vanishing signed expansion for every sign in the metric and tensor with the given reflection law. -/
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

theorem expansion_of_defining (data : SmoothInitialData M) (s : ℝ)
    (hy : y ∈ c.chart.target) (he : c.chart.symm y = p)
    (hφ : ContDiffAt ℝ 2 φ y) (hv : grad φ y ≠ 0) (hz : φ y = 0)
    (hi : ∀ᶠ z in 𝓝 y, c.chart.symm z ∈ D ↔ φ z ≤ 0) :
    BoundAt data s k D p ↔ chartExpansion data c s φ y ≤ k := by
  subst p
  exact ⟨fun h => h c y hy rfl φ hφ hv hz (hi.mono fun _ h' => h'.mp),
    fun h => boundAt_of_chart_sublevel hy hφ hv (hi.mono fun _ h' ha =>
      h'.mpr (ha.trans_eq hz)) h⟩

theorem ReflectiveSide.minimal (hΩ : ReflectiveSide J Ω)
    (hcover : ∀ p, p ∈ closure Ω ∨ J.map p ∈ closure Ω) (hp : p ∈ frontier Ω)
    (s k : ℝ) : BoundAt data s k (closure Ω) p ↔ 0 ≤ k := by
  obtain ⟨c,y,hy,he,φ,hφ,hv,hz,hs⟩ := hΩ.seam hcover hp
  have hu : y ∈ (J.atlas c).chart.target := by rwa [J.atlas_target]
  have he' : (J.atlas c).chart.symm y = p := by rw [J.atlas_inverse,he,hΩ.fixed _ hp]
  have hn : grad (fun z => -φ z) y ≠ 0 := by rw [dual_grad_neg]; exact neg_ne_zero.mpr hv
  have h₁ := fun {t} => expansion_of_defining (k:=t) data s hy he hφ hv hz
    (hs.mono fun _ h => h.1)
  have h₂ := fun {t} => expansion_of_defining (k:=t) data s hu he' hφ.neg hn
    (show -φ y = 0 by rw [hz,neg_zero]) (hs.mono fun _ h => h.2)
  have ha : ∀ t : ℝ, chartExpansion data c s φ y ≤ t ↔ -chartExpansion data c s φ y ≤ t := by
    intro t
    rw [← chartExpansion_mirror J hy]
    exact h₁.symm.trans h₂
  have hx := (ha _).mp le_rfl
  have hw := (ha _).mpr le_rfl
  rw [h₁,show chartExpansion data c s φ y = 0 by linarith only [hx,hw]]

theorem ReflectiveSide.expansion (hΩ : ReflectiveSide J Ω)
    (hcover : ∀ p, p ∈ closure Ω ∨ J.map p ∈ closure Ω) (s : ℝ) :
    ExpansionBound data s 0 (closure Ω) := by
  apply expansion_of_frontier
  intro p _ hp
  exact (hΩ.minimal hcover (frontier_closure_subset hp) s 0).mpr le_rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
