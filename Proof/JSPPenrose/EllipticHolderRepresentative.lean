module

public import JSPPenrose.EllipticOscillationIteration
public import JSPPenrose.EssentialOscillationRepresentative
public import JSPPenrose.GeometricModulusHolder

/-!
Every locally bounded scalar solution of the measurable uniformly
elliptic divergence equation with L6 vector forcing has a Holder
continuous representative on the concentric half ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

private theorem continuous_range_of_ae
    {dimension : ℕ} {domain : Set (EuclideanSpace ℝ (Fin dimension))}
    (hdomain : IsOpen domain) {function value : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hcontinuous : ContinuousOn function domain)
    (hequal : function =ᵐ[volume.restrict domain] value)
    {lower upper : ℝ} (horder : lower ≤ upper)
    (hrange : ∀ᵐ point ∂volume.restrict domain, lower ≤ value point ∧ value point ≤ upper) :
    ∀ point ∈ domain, lower ≤ function point ∧ function point ≤ upper := by
  have hclamp : (fun point => max lower (min upper (function point)))
      =ᵐ[volume.restrict domain] function := by
    filter_upwards [hequal, hrange] with point hequal hpoint
    rw [hequal, min_eq_right hpoint.2, max_eq_right hpoint.1]
  have hclampContinuous : ContinuousOn
      (fun point => max lower (min upper (function point))) domain := by
    intro point hpoint
    exact (tendsto_const_nhds (x := lower)).max
      ((tendsto_const_nhds (x := upper)).min (hcontinuous point hpoint))
  have heqOn := Measure.eqOn_open_of_ae_eq hclamp hdomain hclampContinuous hcontinuous
  intro point hpoint
  have hlower : lower ≤ max lower (min upper (function point)) := le_max_left _ _
  have hupper : max lower (min upper (function point)) ≤ upper :=
    max_le horder (min_le_left _ _)
  have hequalAt := heqOn hpoint
  change max lower (min upper (function point)) = function point at hequalAt
  rw [hequalAt] at hlower hupper
  exact ⟨hlower, hupper⟩

theorem exists_holder_representative_of_bounded_elliptic_equation
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ) (hradius : 0 < radius)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius)))
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (hbound : ∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ coefficientBound)
    (hflux : flux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 (ball center radius),
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb (ball center radius)) index.succ)) = 0)
    (hforcing : MemLp forcing 6 (volume.restrict (ball center radius)))
    (lower upper : ℝ) (horder : lower ≤ upper)
    (hrange : ∀ᵐ point ∂volume.restrict (ball center radius),
      lower ≤ graph 0 point ∧ graph 0 point ≤ upper) :
    ∃ representative : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn representative (ball center (radius / 2)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 2))] graph 0) ∧
      (∀ point ∈ ball center (radius / 2), lower ≤ representative point ∧ representative point ≤ upper) ∧
      ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 2), ∀ y ∈ ball center (radius / 2),
          |representative y - representative x| ≤ constant * dist y x ^ exponent := by
  obtain ⟨rate, hrate, hrateSmall, boundConstant, hboundConstant, hiteration⟩ :=
    exists_geometric_elliptic_oscillation ellipticity coefficientBound hellipticity hcoefficientBound
  let innerRadius := radius / 2
  have hinnerRadius : 0 < innerRadius := half_pos hradius
  let uniformBound := boundConstant * (upper - lower + innerRadius ^ (1 / 2 : ℝ) *
    (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal)
  have huniformBound : 0 ≤ uniformBound := by
    dsimp only [uniformBound]
    exact mul_nonneg hboundConstant.le (add_nonneg (sub_nonneg.mpr horder)
      (mul_nonneg (Real.rpow_nonneg hinnerRadius.le _) ENNReal.toReal_nonneg))
  have hintervals (point : EuclideanSpace ℝ (Fin 3)) (hpoint : point ∈ ball center innerRadius) :
      ∃ low high : ℕ → ℝ, Monotone low ∧ Antitone high ∧ (∀ index, low index ≤ high index) ∧
        (∀ index, ∀ᵐ other ∂volume.restrict (ball point (quarterRadius innerRadius index)),
          low index ≤ graph 0 other ∧ graph 0 other ≤ high index) ∧
        ∀ index, high index - low index ≤ uniformBound * rate ^ index := by
    have hsubset : ball point innerRadius ⊆ ball center radius := by
      apply ball_subset_ball'
      change radius / 2 + dist point center ≤ radius
      have hdist : dist point center < radius / 2 := hpoint
      linarith
    obtain ⟨restrictedGraph, restrictedFlux, restrictedForcing, hrestrictedGraph, hcomponents,
      hforcingFormula, hrestrictedCoercive, hrestrictedBound, hrestrictedFlux, hrestrictedWeak⟩ :=
      exists_restricted_elliptic_equation isOpen_ball.measurableSet isOpen_ball.measurableSet
        hsubset graph hgraph coefficient flux forcing ellipticity coefficientBound hcoercive hbound hflux hweak
    obtain ⟨hrestrictedSix, hrestrictedNorm⟩ :=
      restricted_forcing_six_bound hsubset forcing hforcing restrictedForcing hforcingFormula
    have hrestrictedRange : ∀ᵐ other ∂volume.restrict (ball point innerRadius),
        lower ≤ restrictedGraph 0 other ∧ restrictedGraph 0 other ≤ upper := by
      filter_upwards [hcomponents 0, ae_restrict_of_ae_restrict_of_subset hsubset hrange]
        with other hequal hrangeAt
      simpa only [hequal] using hrangeAt
    obtain ⟨low, high, hlowZero, hhighZero, hlowMono, hhighAnti, hnewOrder, hnewRange, hwidth⟩ :=
      hiteration point innerRadius hinnerRadius restrictedGraph hrestrictedGraph coefficient
        restrictedFlux restrictedForcing hrestrictedCoercive hrestrictedBound hrestrictedFlux
        hrestrictedWeak hrestrictedSix lower upper horder hrestrictedRange
    refine ⟨low, high, hlowMono, hhighAnti, hnewOrder, ?_, ?_⟩
    · intro index
      have hcomponent := ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (quarterRadius_le hinnerRadius.le index)) (hcomponents 0)
      filter_upwards [hcomponent, hnewRange index] with other hequal hother
      simpa only [hequal] using hother
    · intro index
      apply (hwidth index).trans
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hrate.le index)
      apply mul_le_mul_of_nonneg_left _ hboundConstant.le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrestrictedNorm
        (Real.rpow_nonneg hinnerRadius.le _))
  have hradiiLimit : Tendsto (quarterRadius innerRadius) atTop (𝓝 0) := by
    change Tendsto (fun index => innerRadius * (1 / 4 : ℝ) ^ index) atTop (𝓝 0)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul innerRadius
  obtain ⟨representative, hcontinuous, hequal, hmodulus⟩ :=
    continuous_representative_of_shrinking_intervals volume (ball center innerRadius) isOpen_ball
      (graph 0) (quarterRadius innerRadius) (quarterRadius_pos hinnerRadius) hradiiLimit
      uniformBound rate huniformBound hrate.le hrateSmall hintervals
  have hfinalRange := continuous_range_of_ae isOpen_ball hcontinuous hequal horder
    (ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (show innerRadius ≤ radius by dsimp only [innerRadius]; linarith)) hrange)
  obtain ⟨exponent, hexponent, constant, hconstant, hholder⟩ :=
    holder_bound_of_geometric_modulus hinnerRadius (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1) hrate hrateSmall huniformBound (sub_nonneg.mpr horder)
      (fun x hx y hy => abs_le.mpr ⟨by linarith [(hfinalRange x hx).2, (hfinalRange y hy).1],
        by linarith [(hfinalRange x hx).1, (hfinalRange y hy).2]⟩)
      (fun x hx y hy index hdist => hmodulus x hx index y hy hdist)
  exact ⟨representative, hcontinuous, hequal, hfinalRange, exponent, hexponent,
    constant, hconstant, hholder⟩

end

end JSPPenrose.DeGiorgi
