import JSPPenrose.PreparedRiemannianReduction

/-! Passing to the limit in both analytic errors. This theorem is conditional on the displayed Riemannian Penrose inequality for a half with minimal boundary. -/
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

theorem energy_bound_of_minimal_half_inequality
    (hR : ∀ (D : SmoothInitialData M) E, MinimalHalf D Ω S c b E →
      penroseAreaRadius (halfArea D Ω) ≤ E) (hj : J.Exchanges c b)
    (geom : PreparedHeightGeometry data c b r₁ r₂ rate) (hrate : 1/2 < rate)
    {s : ℝ} (hs : 1/2 < s)
    (hg : TensorDecay 3 s (fun x => c.metricInCoordinates data x - 1))
    (hmpos : ∀ q, 0 < constraintMargin data q)
    (hmend : ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)), ∃ L > (0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
      r < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ constraintMargin data (e.chart.symm y))
    (hΩ : SmoothHalf J Ω S c)
    (ha : TraceAllowance data a)
    (he : SeparatedSign data Ω base 1 a) (hw : SeparatedSign data Ω base (-1) a)
    {f' : M → N} {C : ℝ≥0} (hc : Compression data base Ω f' C)
    {m : ℝ} (hm : Tendsto (admEnergyFlux (c.metricInCoordinates data)) atTop (𝓝 m)) :
    penroseAreaRadius base.minimumSmoothEnclosingArea ≤ (C:ℝ)*m := by
  apply radius_limit
  intro ε hε
  obtain ⟨D,E,hE,hd,hA⟩ := prepared_riemannian_reduction hj geom hrate hs hg hmpos hmend hΩ
    ha he hw hc hε hε hm
  exact hA.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hR D E hd).trans hE) (Real.exp_pos _).le) C.property)

end JSPPenrose.FixedProfileJet.ExhaustionData
