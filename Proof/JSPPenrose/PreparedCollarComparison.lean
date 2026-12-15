import JSPPenrose.StripHorizontal
import JSPPenrose.PreparedConditionalEnergy

/-! Package the prepared data and derive the exact area comparison from horizontal control, without a perimeter regularity input. -/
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

variable [T2Space M] [T2Space N] {m : ℝ} {C : ℝ≥0}

structure RestGeometry (data : SmoothInitialData M) (base : SmoothInitialData N)
    (m : ℝ) (C : ℝ≥0) where
  c : SmoothCoordinateChart M
  b : SmoothCoordinateChart M
  J : SheetReflection data
  Ω : Set M
  S : ClosedSurface M
  r₁ : ℝ
  r₂ : ℝ
  rate : ℝ
  s : ℝ
  a : ℝ
  exchange : J.Exchanges c b
  geom : PreparedHeightGeometry data c b r₁ r₂ rate
  decay : 1/2 < rate
  third_rate : 1/2 < s
  third : TensorDecay 3 s (fun x => c.metricInCoordinates data x - 1)
  margin : ∀ q, 0 < constraintMargin data q
  ends : ∀ e ∈ ({c,b}:Set (SmoothCoordinateChart M)), ∃ L > (0:ℝ), ∃ r : ℝ, ∀ y : SpatialPoint,
    r < ‖y‖ → L*‖y‖^(-(4:ℝ)) ≤ constraintMargin data (e.chart.symm y)
  side : SmoothHalf J Ω S c
  allowance : TraceAllowance data a
  black : SeparatedSign data Ω base 1 a
  white : SeparatedSign data Ω base (-1) a
  strip : CollarStrip Ω S.carrier
  exterior : OpenPartialHomeomorph M N
  match_exterior : SmoothMatch strip exterior
  seam : frontier Ω ⊆ interior strip.band
  horizontal : ∃ γ, HorizontalControl strip exterior data base γ C
  energy : Tendsto (admEnergyFlux (c.metricInCoordinates data)) atTop (𝓝 m)

theorem RestGeometry.radius (R : RestGeometry data base m C) :
    penroseAreaRadius base.minimumSmoothEnclosingArea ≤
      (C:ℝ) * penroseAreaRadius (halfArea data R.Ω) := by
  obtain ⟨_,h⟩ := R.horizontal
  exact (penroseAreaRadius_mono
    (h.area R.match_exterior R.side.isOpen R.seam R.side.boundary)).trans_eq
      (radius_mul_sq C.property _)

variable [ConnectedSpace M]

theorem RestGeometry.reduction (R : RestGeometry data base m C)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ D : SmoothInitialData M, ∃ E ≤ m+η, MinimalHalf D R.Ω R.S R.c R.b E ∧
      penroseAreaRadius base.minimumSmoothEnclosingArea ≤
        (C:ℝ) * (Real.exp (2*ε) * penroseAreaRadius (halfArea D R.Ω)) := by
  obtain ⟨D,h,E,hE,hd⟩ := prepared_minimal_half R.exchange R.geom R.decay R.third_rate R.third
    R.margin R.ends R.side R.allowance R.black R.white hε hη R.energy
  exact ⟨D,E,hE,hd,R.radius.trans (mul_le_mul_of_nonneg_left (h.half_radius R.side) C.property)⟩

theorem RestGeometry.energy_bound_of_boundary_comparison (R : RestGeometry data base m C)
    (hR : ∀ (D : SmoothInitialData M) E, MinimalHalf D R.Ω R.S R.c R.b E →
      penroseAreaRadius (halfArea D R.Ω) ≤ E) :
    penroseAreaRadius base.minimumSmoothEnclosingArea ≤ (C:ℝ)*m := by
  apply radius_limit
  intro ε hε
  obtain ⟨D,E,hE,hd,hA⟩ := R.reduction hε hε
  exact hA.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hR D E hd).trans hE) (Real.exp_pos _).le) C.property)

theorem RestGeometry.counterexample (R : RestGeometry data base m C)
    (hfail : (C:ℝ)*m < penroseAreaRadius base.minimumSmoothEnclosingArea) :
    ∃ D : SmoothInitialData M, ∃ E, MinimalHalf D R.Ω R.S R.c R.b E ∧
      E < penroseAreaRadius (halfArea D R.Ω) := by
  by_contra! h
  exact hfail.not_ge (R.energy_bound_of_boundary_comparison h)

end JSPPenrose.FixedProfileJet.ExhaustionData
