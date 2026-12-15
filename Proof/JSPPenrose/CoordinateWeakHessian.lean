module

public import JSPPenrose.CoordinateViscousJangH2
public import EllipticPdes.Embedding.GagliardoNirenberg

/-!
The proved compact-subset second derivative estimates give actual
weak derivatives of every original gradient component on smaller open
balls. Continuous or classical representatives can be substituted by
their almost-everywhere identities.
-/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_weak_hessian_on_inner_ball
    (center : EuclideanSpace ℝ (Fin 3)) (radius innerRadius : ℝ)
    (hinnerRadius : 0 < innerRadius) (hradii : innerRadius < radius)
    (graph : H1amb (ball center radius))
    (hsecond : ∀ compact : Set (EuclideanSpace ℝ (Fin 3)), IsCompact compact →
      compact ⊆ ball center radius → ∀ direction index : Fin 3,
      ∃ derivative : L2D compact, HasWeakDerivOn compact direction
        (restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet (graph index.succ))) derivative) :
    ∃ hessian : Fin 3 → Fin 3 → L2D (ball center innerRadius),
      ∀ row, HasWeakGradOn (ball center innerRadius) (graph row.succ)
        (fun direction => hessian row direction) := by
  classical
  let middleRadius := (innerRadius + radius) / 2
  let compact := closedBall center middleRadius
  have hmiddle : innerRadius < middleRadius := by dsimp only [middleRadius]; linarith
  have houter : middleRadius < radius := by dsimp only [middleRadius]; linarith
  have hcompact : IsCompact compact := isCompact_closedBall _ _
  have hcompactInside : compact ⊆ ball center radius := closedBall_subset_ball houter
  have hsmallInside : ball center innerRadius ⊆ compact :=
    (ball_subset_ball hmiddle.le).trans ball_subset_closedBall
  choose derivative hderivative using hsecond compact hcompact hcompactInside
  let hessian : Fin 3 → Fin 3 → L2D (ball center innerRadius) := fun row direction =>
    restrictL2 (Ω := ball center innerRadius) (extendL2 hcompact.isClosed.measurableSet (derivative direction row))
  refine ⟨hessian, ?_⟩
  intro row
  let value : L2D compact :=
    restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet (graph row.succ))
  have hweakCompact : HasWeakGradOn compact value (fun direction => derivative direction row) := by
    intro test htest hsupport hsubset direction
    exact hderivative direction row test htest hsupport hsubset
  have hweakSmall := hweakCompact.mono hsmallInside
  have hvalueSmall : (value : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (ball center innerRadius)] graph row.succ :=
    ae_restrict_of_ae_restrict_of_subset hsmallInside
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hcompact.isClosed.measurableSet
        hcompactInside (graph row.succ))
  exact hweakSmall.congr_ae hvalueSmall (fun direction =>
    (coeFn_restrictL2_extendL2_of_subset hcompact.isClosed.measurableSet isOpen_ball.measurableSet
      hsmallInside (derivative direction row)).symm)

end

end JSPPenrose.NonlinearEvans

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_jang_weak_hessian_on_inner_ball
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (radius innerRadius : ℝ)
    (hinnerRadius : 0 < innerRadius) (hradii : innerRadius < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (viscosity : ℝ) (hviscosity : 0 < viscosity)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (forcing : L2D (ball center radius))
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ (chart.jangCoordinateFlux data viscosity point
        (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in ball center radius, forcing point * test point) :
    ∃ hessian : Fin 3 → Fin 3 → L2D (ball center innerRadius),
      ∀ row, HasWeakGradOn (ball center innerRadius) (graph row.succ)
        (fun direction => hessian row direction) := by
  apply exists_weak_hessian_on_inner_ball center radius innerRadius hinnerRadius hradii graph
  intro compact hcompact hinside
  exact chart.exists_interior_jang_second_weak_derivatives data center radius
    (hinnerRadius.trans hradii) htarget viscosity hviscosity graph hgraph forcing hequation hcompact hinside

end

end JSPPenrose.SmoothCoordinateChart
