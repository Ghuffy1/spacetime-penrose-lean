module

public import JSPPenrose.CoordinateViscousJangH2
public import EllipticPdes.Embedding.GagliardoNirenberg
public import EllipticPdes.Regularity.Interior.Support
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
The proved interior second weak derivatives give local L6 integrability
of the same coordinate gradient. All representatives are transferred
from their original L2 classes before applying the Sobolev inequality.
-/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem gradient_memLp_six_of_local_second_derivatives
    (center : EuclideanSpace ℝ (Fin 3)) (radius innerRadius : ℝ)
    (hinnerRadius : 0 < innerRadius) (hradii : innerRadius < radius)
    (graph : H1amb (ball center radius))
    (hsecond : ∀ compact : Set (EuclideanSpace ℝ (Fin 3)), IsCompact compact →
      compact ⊆ ball center radius → ∀ direction index : Fin 3,
      ∃ derivative : L2D compact, HasWeakDerivOn compact direction
        (restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet (graph index.succ))) derivative) :
    MemLp (vectorOfClasses (fun index => graph index.succ)) 6
      (volume.restrict (ball center innerRadius)) := by
  classical
  let middleRadius := (innerRadius + radius) / 2
  let compact := closedBall center middleRadius
  have hinnerMiddle : innerRadius < middleRadius := by dsimp only [middleRadius]; linarith
  have hmiddleRadius : middleRadius < radius := by dsimp only [middleRadius]; linarith
  have hcompact : IsCompact compact := isCompact_closedBall _ _
  have hcompactInside : compact ⊆ ball center radius := closedBall_subset_ball hmiddleRadius
  have hmiddleInside : ball center middleRadius ⊆ ball center radius :=
    ball_subset_ball hmiddleRadius.le
  have hcomponent (index : Fin 3) : MemLp (graph index.succ) 6
      (volume.restrict (ball center innerRadius)) := by
    choose derivative hderivative using hsecond compact hcompact hcompactInside
    let value : L2D compact :=
      restrictL2 (Ω := compact) (extendL2 isOpen_ball.measurableSet (graph index.succ))
    have hweakCompact : HasWeakGradOn compact value (fun direction => derivative direction index) := by
      intro test htest hsupport hinside direction
      exact hderivative direction index test htest hsupport hinside
    have hvalueCompact : (value : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict compact] graph index.succ :=
      coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
        hcompact.isClosed.measurableSet hcompactInside (graph index.succ)
    have hvalueMiddle : (value : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (ball center middleRadius)] graph index.succ :=
      ae_mono (Measure.restrict_mono_set volume ball_subset_closedBall) hvalueCompact
    have hweakMiddle : HasWeakGradOn (ball center middleRadius) (graph index.succ)
        (fun direction => derivative direction index) :=
      (hweakCompact.mono ball_subset_closedBall).congr_ae hvalueMiddle
        (fun _ => Filter.EventuallyEq.rfl)
    obtain ⟨constant, hsobolev⟩ := exists_eLpNorm_six_le center hinnerRadius hinnerMiddle
    exact (hsobolev (graph index.succ) (fun direction => derivative direction index)
      ((Lp.memLp (graph index.succ)).mono_measure (Measure.restrict_mono_set volume hmiddleInside))
      (fun direction => (Lp.memLp (derivative direction index)).mono_measure
        (Measure.restrict_mono_set volume ball_subset_closedBall)) hweakMiddle).1
  have hassembled : MemLp (fun point => WithLp.toLp 2
      (fun index : Fin 3 => graph index.succ point)) 6 (volume.restrict (ball center innerRadius)) :=
    MemLp.of_eval_piLp (fun index => by simpa only [PiLp.toLp_apply] using hcomponent index)
  have hvector : vectorOfClasses (fun index => graph index.succ)
      =ᵐ[volume.restrict (ball center innerRadius)]
      fun point => WithLp.toLp 2 (fun index => graph index.succ point) :=
    ae_mono (Measure.restrict_mono_set volume (ball_subset_ball hradii.le))
      (vectorOfClasses_ae (fun index => graph index.succ))
  exact hassembled.ae_eq hvector.symm

end

end JSPPenrose.NonlinearEvans

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem jang_gradient_memLp_six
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
    MemLp (vectorOfClasses (fun index => graph index.succ)) 6
      (volume.restrict (ball center innerRadius)) := by
  apply gradient_memLp_six_of_local_second_derivatives center radius innerRadius
    hinnerRadius hradii graph
  intro compact hcompact hinside
  exact chart.exists_interior_jang_second_weak_derivatives data center radius
    (hinnerRadius.trans hradii) htarget viscosity hviscosity graph hgraph forcing hequation
    hcompact hinside

end

end JSPPenrose.SmoothCoordinateChart
