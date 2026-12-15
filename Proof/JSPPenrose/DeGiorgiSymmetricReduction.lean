module

public import JSPPenrose.LocalAffineGraph
public import JSPPenrose.DeGiorgiOscillationReduction

/-!
The two signs of a normalized solution share the same ellipticity and
forcing bounds. One zero sublevel set has at least half the measure, so
the one-sided reduction contracts one end of the value interval.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

theorem exists_symmetric_oscillation_reduction
    (center : EuclideanSpace ℝ (Fin 3))
    (innerRadius phaseRadius graphRadius outerRadius ellipticity coefficientBound : ℝ)
    (hinner : 0 ≤ innerRadius) (hphase : innerRadius < phaseRadius)
    (hgraph : phaseRadius < graphRadius) (houter : graphRadius < outerRadius)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound) :
    ∃ sourceThreshold > 0, ∃ reduction > 0, reduction < 1 ∧
      ∀ (graph : H1amb (ball center outerRadius)), graph ∈ W12 (ball center outerRadius) →
      ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center outerRadius))),
      (∀ᵐ point ∂volume.restrict (ball center outerRadius), ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      (∀ᵐ point ∂volume.restrict (ball center outerRadius), ‖coefficient point‖ ≤ coefficientBound) →
      (flux =ᵐ[volume.restrict (ball center outerRadius)] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
      (∀ test : H01 (ball center outerRadius),
        inner ℝ flux (vectorOfClasses (fun index => (test : H1amb (ball center outerRadius)) index.succ)) = 0) →
      MemLp forcing 6 (volume.restrict (ball center outerRadius)) →
      (eLpNorm forcing 6 (volume.restrict (ball center outerRadius))).toReal ≤ sourceThreshold →
      (∀ᵐ point ∂volume.restrict (ball center outerRadius), |graph 0 point| ≤ 1) →
      (∀ᵐ point ∂volume.restrict (ball center innerRadius), graph 0 point ≤ 1 - reduction) ∨
        (∀ᵐ point ∂volume.restrict (ball center innerRadius), -1 + reduction ≤ graph 0 point) := by
  let measure := volume.restrict (ball center phaseRadius)
  have hphasePositive : 0 < phaseRadius := lt_of_le_of_lt hinner hphase
  letI : NeZero measure := ⟨by
    intro hequal
    apply (isOpen_ball.measure_ne_zero volume ⟨center, mem_ball_self hphasePositive⟩)
    exact Measure.restrict_eq_zero.mp hequal⟩
  have hhalf : 0 < measure.real univ / 2 := half_pos measureReal_univ_pos
  obtain ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, hupper⟩ :=
    exists_upper_oscillation_reduction center innerRadius phaseRadius graphRadius outerRadius
      ellipticity coefficientBound (measure.real univ / 2) hinner hphase hgraph houter
      hellipticity hcoefficientBound hhalf
  refine ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, ?_⟩
  intro graph hgraphMember coefficient flux forcing hcoercive hbound hflux hweak hforcing hforcingSmall hvalue
  let low := {point | graph 0 point ≤ 0}
  let high := {point | 0 ≤ graph 0 point}
  have hcover : low ∪ high = univ := by
    ext point
    change (graph 0 point ≤ (0 : ℝ) ∨ (0 : ℝ) ≤ graph 0 point) ↔ True
    exact iff_true_intro (le_total (graph 0 point) (0 : ℝ))
  have hsum : measure.real univ ≤ measure.real low + measure.real high := by
    rw [← hcover]
    exact measureReal_union_le low high
  have hsign : measure.real univ / 2 ≤ measure.real low ∨
      measure.real univ / 2 ≤ measure.real high := by
    by_contra h
    push_neg at h
    linarith
  rcases hsign with hlow | hhigh
  · left
    exact hupper graph hgraphMember coefficient flux forcing hcoercive hbound hflux hweak
      hforcing hforcingSmall (hvalue.mono fun _ h => (le_abs_self _).trans h) hlow
  · right
    let negativeGraph := affineGraph graph (-1) 0
    have hnegativeValue := affineGraph_zero_ae graph (-1) 0
    have hnegativeMember := affineGraph_mem_W12 isOpen_ball hgraphMember (-1) 0
    obtain ⟨hnegativeFlux, hnegativeWeak⟩ := affine_graph_weak_equation
      graph coefficient flux forcing hflux hweak (-1) 0
    obtain ⟨hnegativeForcing, hnegativeNorm⟩ := scaled_forcing_six forcing hforcing (-1)
    have hnegativeSmall : (eLpNorm ((-1 : ℝ) • forcing :
        Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center outerRadius))) 6
        (volume.restrict (ball center outerRadius))).toReal ≤ sourceThreshold := by
      rw [hnegativeNorm]
      simpa only [abs_neg, abs_one, one_mul] using hforcingSmall
    have hnegativeUpper : ∀ᵐ point ∂volume.restrict (ball center outerRadius), negativeGraph 0 point ≤ 1 := by
      filter_upwards [hnegativeValue, hvalue] with point hequal hpoint
      change affineGraph graph (-1) 0 0 point ≤ 1
      rw [hequal]
      linarith [(abs_le.mp hpoint).1]
    have hnegativeLow : measure.real univ / 2 ≤ measure.real {point | negativeGraph 0 point ≤ 0} := by
      have hset : {point | negativeGraph 0 point ≤ 0} =ᵐ[measure] high := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (ball_subset_ball (hgraph.trans houter).le) hnegativeValue] with point hequal
        change ((affineGraph graph (-1) 0) 0 point ≤ (0 : ℝ)) ↔ ((0 : ℝ) ≤ graph 0 point)
        rw [hequal]
        simp only [neg_one_mul, add_zero, neg_nonpos]
      have hequal := congrArg ENNReal.toReal (measure_congr hset)
      exact hhigh.trans_eq hequal.symm
    have hnegative := hupper negativeGraph hnegativeMember coefficient ((-1 : ℝ) • flux) ((-1 : ℝ) • forcing)
      hcoercive hbound hnegativeFlux hnegativeWeak hnegativeForcing hnegativeSmall hnegativeUpper hnegativeLow
    filter_upwards [hnegative, ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (hphase.trans (hgraph.trans houter)).le) hnegativeValue]
      with point hpoint hequal
    rw [hequal] at hpoint
    linarith

end

end JSPPenrose.DeGiorgi
