import JSPPenrose.ReflectiveHalf
import JSPPenrose.PhysicalSharpHeight

/-! From the two signed comparisons to a complete, time-symmetric, asymptotically flat comparison metric with a smooth minimal seam. -/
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

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {e : SmoothCoordinateChart N}
  {L : Set M} {F A H : Set N}
variable [T2Space N] {a : ℝ}
variable [T2Space M] [ConnectedSpace M] {J : SheetReflection data} {b : SmoothCoordinateChart M}
    {r₁ r₂ rate ε η : ℝ} {S : ClosedSurface M}

theorem prepared_minimal_half (hj : J.Exchanges c b)
    (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hrate : 1/2 < rate)
    {s : ℝ} (hs : 1/2 < s)
    (hg : TensorDecay 3 s (fun x => c.metricInCoordinates data x - 1))
    (hmpos : ∀ q, 0 < constraintMargin data q)
    (hmend : ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)), ∃ L > (0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ constraintMargin data (e.chart.symm y))
    (hΩ : SmoothHalf J Ω S c)
    (ha : TraceAllowance data a)
    (he : SeparatedSign data Ω base 1 a) (hw : SeparatedSign data Ω base (-1) a)
    (hε : 0 < ε) (hη : 0 < η)
    {m : ℝ} (hm : Tendsto (admEnergyFlux (c.metricInCoordinates data)) atTop (𝓝 m)) :
    ∃ D : SmoothInitialData M, IntrinsicComparison data D J c b rate ε η ∧
      ∃ E ≤ m+η, MinimalHalf D Ω S c b E := by
  obtain ⟨D,h,hi,_,_,E,hE,q,hq,hd⟩ :=
    prepared_differentiated_metric hj geom hrate hs hg hmpos hmend hΩ.toReflectiveSide
      hΩ.side ha he hw hε hη hm
  exact ⟨D,h,E,hE,h.minimal_half geom hΩ hi hq hd⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
