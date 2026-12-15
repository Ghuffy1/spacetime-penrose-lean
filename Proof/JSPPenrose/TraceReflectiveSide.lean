import JSPPenrose.TraceIntrinsicSupport
import JSPPenrose.TraceReverseTest

/-! A separating hypersurface fixed by reflection cannot meet a set of strictly negative support expansion. -/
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

structure ReflectiveSide (J : SheetReflection data) (Ω : Set M) : Prop where
  isOpen : IsOpen Ω
  fixed : ∀ p ∈ frontier Ω, J.map p = p
  separates : ∀ p ∈ frontier Ω, ∃ c : SmoothCoordinateChart M,
    ∃ y ∈ c.chart.target, c.chart.symm y = p ∧
      ∃ φ : SpatialPoint → ℝ, ContDiffAt ℝ 2 φ y ∧ grad φ y ≠ 0 ∧ φ y = 0 ∧
        ∀ᶠ z in 𝓝 y, (c.chart.symm z ∈ closure Ω → φ z ≤ 0) ∧
          (J.map (c.chart.symm z) ∈ closure Ω → 0 ≤ φ z)

variable {J : SheetReflection data}

theorem chartExpansion_mirror (J : SheetReflection data) (hy : y ∈ c.chart.target)
    (φ : SpatialPoint → ℝ) (s : ℝ) :
    chartExpansion data (J.atlas c) s (fun z => -φ z) y = -chartExpansion data c s φ y := by
  apply levelTest_reverse _ (J.atlas_tensor c hy)
  exact (c.chart.open_target.eventually_mem hy).mono fun _ hz => J.atlas_metric c hz

theorem ReflectiveSide.excludes (hΩ : ReflectiveSide J Ω) (hd : D ⊆ closure Ω)
    (h : ExpansionBound data s k D) (hk : k < 0) : D ⊆ Ω := by
  intro p hp
  by_contra hn
  have hb : p ∈ frontier Ω := ⟨hd hp,fun he => hn (interior_subset he)⟩
  obtain ⟨c,y,hy,he,φ,hφ,hv,hz,hside⟩ := hΩ.separates p hb
  have h₁ := h c y hy (he.symm ▸ hp) φ hφ hv hz
    (hside.mono fun _ h' ha => h'.1 (hd ha))
  have h₂ := h (J.atlas c) y (by rwa [J.atlas_target])
    (by rw [J.atlas_inverse,he,hΩ.fixed _ hb]; exact hp)
    (fun z => -φ z) hφ.neg (by rw [dual_grad_neg]; exact neg_ne_zero.mpr hv)
    (by rw [hz,neg_zero]) (hside.mono fun _ h' ha => neg_nonpos.mpr (h'.2 (hd ha)))
  rw [chartExpansion_mirror J hy] at h₂
  linarith only [h₁,h₂,hk]

end JSPPenrose.FixedProfileJet.ExhaustionData
