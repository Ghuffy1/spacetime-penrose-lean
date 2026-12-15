import JSPPenrose.HalfMetricArea

/-! Quantitative reduction to the enclosing-area comparison on a complete Riemannian double. The area estimate here is independent of the Riemannian mass inequality. -/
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

theorem prepared_riemannian_reduction (hj : J.Exchanges c b)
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
    (hε : 0 < ε) (hη : 0 < η)
    {m : ℝ} (hm : Tendsto (admEnergyFlux (c.metricInCoordinates data)) atTop (𝓝 m)) :
    ∃ D : SmoothInitialData M, ∃ E ≤ m+η, MinimalHalf D Ω S c b E ∧
      penroseAreaRadius base.minimumSmoothEnclosingArea ≤
        (C:ℝ) * (Real.exp (2*ε) * penroseAreaRadius (halfArea D Ω)) := by
  obtain ⟨D,h,E,hE,hd⟩ := prepared_minimal_half hj geom hrate hs hg hmpos hmend hΩ ha he hw hε hη hm
  exact ⟨D,E,hE,hd,hc.comparison h hΩ⟩

theorem radius_limit {A m C : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → A ≤ C * (Real.exp (2*ε) * (m+ε))) :
    A ≤ C * m := by
  have hc : Continuous (fun ε : ℝ => C * (Real.exp (2*ε) * (m+ε))) := by fun_prop
  have ht := ge_of_tendsto ((hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    (eventually_mem_nhdsWithin.mono fun _ he => h _ he)
  simpa only [mul_zero,Real.exp_zero,add_zero,one_mul] using ht

end JSPPenrose.FixedProfileJet.ExhaustionData
