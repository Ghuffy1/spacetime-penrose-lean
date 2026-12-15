import JSPPenrose.ReflectiveSurface
import JSPPenrose.PreparedDifferentiatedMetric

/-! A smooth connected half of a double and the intrinsic hypotheses on its time-symmetric metric. -/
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

variable {J : SheetReflection data} {b : SmoothCoordinateChart M}
  {r₁ r₂ rate ε η : ℝ} {S : ClosedSurface M}

structure SmoothHalf (J : SheetReflection data) (Ω : Set M) (S : ClosedSurface M)
    (c : SmoothCoordinateChart M) : Prop extends ReflectiveSide J Ω where
  boundary : frontier Ω = S.carrier
  nonempty : S.carrier.Nonempty
  connected : IsConnected Ω
  opposite : ∀ x ∈ Ω, J.map x ∉ Ω
  split : ∀ x, x ∈ Ω ∨ J.map x ∈ Ω ∨ x ∈ frontier Ω
  tail : ∃ R, ∀ y : SpatialPoint, R < ‖y‖ → c.chart.symm y ∈ Ω

theorem SmoothHalf.cover (h : SmoothHalf J Ω S c) (p : M) :
    p ∈ closure Ω ∨ J.map p ∈ closure Ω := by
  rcases h.split p with hp|hp|hp
  · exact Or.inl (subset_closure hp)
  · exact Or.inr (subset_closure hp)
  · exact Or.inl hp.1

theorem SmoothHalf.side (h : SmoothHalf J Ω S c) (p : M) :
    p ∈ Ω ∨ J.map p ∈ Ω ∨ J.map p = p :=
  (h.split p).imp_right fun he => he.imp_right (h.fixed p)

theorem SmoothHalf.transport (h : SmoothHalf J Ω S c)
    {D : SmoothInitialData M} {I : SheetReflection D} (he : I.map = J.map) :
    SmoothHalf I Ω S c where
  isOpen := h.isOpen
  fixed := by rw [he]; exact h.fixed
  separates := by rw [he]; exact h.separates
  boundary := h.boundary
  nonempty := h.nonempty
  connected := h.connected
  opposite := by rw [he]; exact h.opposite
  split := by rw [he]; exact h.split
  tail := h.tail

variable [T2Space M]

local instance ReflectiveHalfMeas : MeasurableSpace M := borel M
local instance ReflectiveHalfBorel : BorelSpace M := ⟨rfl⟩

structure MinimalHalf (D : SmoothInitialData M) (Ω : Set M) (S : ClosedSurface M)
    (c b : SmoothCoordinateChart M) (E : ℝ) : Prop where
  geometry : ∃ r₁ r₂ q, 1/2 < q ∧ PreparedHeightGeometry D c b r₁ r₂ q
  complete : D.IsComplete
  positive : ∀ p, 0 < D.scalarCurvature p
  integrable : Integrable D.scalarCurvature D.volume
  zero : ∀ p, D.secondFundamentalForm p = 0
  symmetry : ∃ I : SheetReflection D, I.Exchanges c b ∧ SmoothHalf I Ω S c
  minimal : ∃ ν : S.embedded.UnitNormalField D, ∀ x, ν.meanCurvature x = 0
  energy : Tendsto (admEnergyFlux (c.metricInCoordinates D)) atTop (𝓝 E)

theorem IntrinsicComparison.minimal_half {D : SmoothInitialData M}
    (h : IntrinsicComparison data D J c b rate ε η)
    (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hΩ : SmoothHalf J Ω S c)
    (hi : Integrable D.scalarCurvature D.volume) {q E : ℝ} (hq : 1/2 < q)
    (hd : ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)),
        TensorDecay 2 q (fun x => e.metricInCoordinates D x - 1) ∧
        Tendsto (admEnergyFlux (e.metricInCoordinates D)) atTop (𝓝 E)) :
    MinimalHalf D Ω S c b E := by
  obtain ⟨I,he,hex⟩ := h.reflection
  have hΩ' := hΩ.transport he
  exact ⟨⟨r₁,r₂,q,hq,geom.disjoint,by linarith only [hq],geom.first_exterior,
    geom.second_exterior,geom.interior,geom.core,geom.initial,(hd c (by simp)).1,
    (hd b (by simp)).1,∅,isCompact_empty,fun x _ => h.zero x⟩,
    h.complete,h.positive,hi,h.zero,⟨I,hex,hΩ'⟩,
    hΩ'.surface_minimal hΩ'.cover S hΩ.boundary geom.interior,(hd c (by simp)).2⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
