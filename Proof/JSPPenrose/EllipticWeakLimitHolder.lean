module

public import JSPPenrose.EllipticHolderRepresentative
public import JSPPenrose.WeakL2ShrinkingIntervals

/-!
Uniform ellipticity, forcing and value bounds give a Holder
representative of a weak L2 limit. Every approximating equation keeps
its own measurable coefficient; no coefficient convergence is needed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

theorem exists_holder_representative_of_weak_elliptic_limit
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ) (hradius : 0 < radius)
    (graphs : ℕ → H1amb (ball center radius))
    (hgraphs : ∀ number, graphs number ∈ W12 (ball center radius))
    (limit : L2D (ball center radius))
    (hweakLimit : ∀ test : L2D (ball center radius),
      Tendsto (fun number => inner ℝ (graphs number 0) test) atTop (𝓝 (inner ℝ limit test)))
    (coefficients : ℕ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (fluxes forcings : ℕ → Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius)))
    (ellipticity coefficientBound forcingBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hforcingBound : 0 ≤ forcingBound)
    (hcoercive : ∀ number, ∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficients number point vector) vector)
    (hbound : ∀ number, ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖coefficients number point‖ ≤ coefficientBound)
    (hflux : ∀ number, fluxes number =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficients number point (vectorOfClasses (fun index => graphs number index.succ) point) -
        forcings number point)
    (hequation : ∀ number, ∀ test : H01 (ball center radius),
      inner ℝ (fluxes number) (vectorOfClasses (fun index =>
        (test : H1amb (ball center radius)) index.succ)) = 0)
    (hforcing : ∀ number, MemLp (forcings number) 6 (volume.restrict (ball center radius)))
    (hforcingNorm : ∀ number,
      (eLpNorm (forcings number) 6 (volume.restrict (ball center radius))).toReal ≤ forcingBound)
    (lower upper : ℝ) (horder : lower ≤ upper)
    (hrange : ∀ number, ∀ᵐ point ∂volume.restrict (ball center radius),
      lower ≤ graphs number 0 point ∧ graphs number 0 point ≤ upper) :
    ∃ representative : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn representative (ball center (radius / 2)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 2))] limit) ∧
      ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 2), ∀ y ∈ ball center (radius / 2),
          |representative y - representative x| ≤ constant * dist y x ^ exponent := by
  obtain ⟨rate, hrate, hrateSmall, boundConstant, hboundConstant, hiteration⟩ :=
    exists_geometric_elliptic_oscillation ellipticity coefficientBound hellipticity hcoefficientBound
  let innerRadius := radius / 2
  have hinnerRadius : 0 < innerRadius := half_pos hradius
  let uniformBound := boundConstant * (upper - lower + innerRadius ^ (1 / 2 : ℝ) * forcingBound)
  have huniformBound : 0 ≤ uniformBound := by
    exact mul_nonneg hboundConstant.le (add_nonneg (sub_nonneg.mpr horder)
      (mul_nonneg (Real.rpow_nonneg hinnerRadius.le _) hforcingBound))
  have hintervals (point : EuclideanSpace ℝ (Fin 3)) (hpoint : point ∈ ball center innerRadius) :
      ∃ low high : ℕ → ℝ, Monotone low ∧ Antitone high ∧ (∀ index, low index ≤ high index) ∧
        (∀ index, ∀ᵐ other ∂volume.restrict (ball point (quarterRadius innerRadius index)),
          low index ≤ limit other ∧ limit other ≤ high index) ∧
        ∀ index, high index - low index ≤ uniformBound * rate ^ index := by
    have hsubset : ball point innerRadius ⊆ ball center radius := by
      apply ball_subset_ball'
      change radius / 2 + dist point center ≤ radius
      have hdist : dist point center < radius / 2 := hpoint
      linarith
    let restrictValue := fun value : L2D (ball center radius) =>
      restrictL2 (Ω := ball point innerRadius) (extendL2 isOpen_ball.measurableSet value)
    have hrestrictedWeak := weak_L2_limit_restriction isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset (fun number => graphs number 0) limit hweakLimit
    have hsingle (number index : ℕ) : ∃ newLower newUpper,
        lower ≤ newLower ∧ newUpper ≤ upper ∧ newLower ≤ newUpper ∧
        (∀ᵐ other ∂volume.restrict (ball point (quarterRadius innerRadius index)),
          newLower ≤ restrictValue (graphs number 0) other ∧
            restrictValue (graphs number 0) other ≤ newUpper) ∧
        newUpper - newLower ≤ uniformBound * rate ^ index := by
      obtain ⟨restrictedGraph, restrictedFlux, restrictedForcing, hrestrictedGraph, hcomponents,
        hforcingFormula, hrestrictedCoercive, hrestrictedBound, hrestrictedFlux, hrestrictedEquation⟩ :=
        exists_restricted_elliptic_equation isOpen_ball.measurableSet isOpen_ball.measurableSet
          hsubset (graphs number) (hgraphs number) (coefficients number) (fluxes number) (forcings number)
          ellipticity coefficientBound (hcoercive number) (hbound number) (hflux number) (hequation number)
      obtain ⟨hrestrictedSix, hrestrictedNorm⟩ :=
        restricted_forcing_six_bound hsubset (forcings number) (hforcing number) restrictedForcing hforcingFormula
      have hrestrictedRange : ∀ᵐ other ∂volume.restrict (ball point innerRadius),
          lower ≤ restrictedGraph 0 other ∧ restrictedGraph 0 other ≤ upper := by
        filter_upwards [hcomponents 0, ae_restrict_of_ae_restrict_of_subset hsubset (hrange number)]
          with other hequal hpoint
        simpa only [hequal] using hpoint
      obtain ⟨low, high, hlowZero, hhighZero, hlowMono, hhighAnti, hnewOrder, hnewRange, hwidth⟩ :=
        hiteration point innerRadius hinnerRadius restrictedGraph hrestrictedGraph (coefficients number)
          restrictedFlux restrictedForcing hrestrictedCoercive hrestrictedBound hrestrictedFlux
          hrestrictedEquation hrestrictedSix lower upper horder hrestrictedRange
      refine ⟨low index, high index, ?_, ?_, hnewOrder index, ?_, ?_⟩
      · rw [← hlowZero]
        exact hlowMono (Nat.zero_le index)
      · rw [← hhighZero]
        exact hhighAnti (Nat.zero_le index)
      · have hsmallSubset : ball point (quarterRadius innerRadius index) ⊆ ball point innerRadius :=
          ball_subset_ball (quarterRadius_le hinnerRadius.le index)
        filter_upwards [hnewRange index,
          ae_restrict_of_ae_restrict_of_subset hsmallSubset (hcomponents 0),
          ae_restrict_of_ae_restrict_of_subset hsmallSubset
            (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
              hsubset (graphs number 0))] with other hpoint hcomponent hrestricted
        change low index ≤ restrictValue (graphs number 0) other ∧
          restrictValue (graphs number 0) other ≤ high index
        simpa only [restrictValue, hrestricted, hcomponent] using hpoint
      · apply (hwidth index).trans
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hrate.le index)
        apply mul_le_mul_of_nonneg_left _ hboundConstant.le
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (hrestrictedNorm.trans (hforcingNorm number)) (Real.rpow_nonneg hinnerRadius.le _)) _
    obtain ⟨low, high, hlowMono, hhighAnti, hnewOrder, hnewRange, hwidth⟩ :=
      nested_intervals_of_weak_L2_limit point hinnerRadius
        (fun number => restrictValue (graphs number 0)) (restrictValue limit) hrestrictedWeak
        lower upper uniformBound rate horder huniformBound hrate.le hsingle
    refine ⟨low, high, hlowMono, hhighAnti, hnewOrder, ?_, hwidth⟩
    intro index
    have hcomponent := ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (quarterRadius_le hinnerRadius.le index))
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset limit)
    filter_upwards [hnewRange index, hcomponent] with other hpoint hequal
    simpa only [restrictValue, hequal] using hpoint
  have hradiiLimit : Tendsto (quarterRadius innerRadius) atTop (𝓝 0) := by
    rw [show quarterRadius innerRadius = (fun k : ℕ => innerRadius*(1/4:ℝ)^k) by funext k; rfl]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul innerRadius
  obtain ⟨representative, hcontinuous, hequal, hmodulus⟩ :=
    continuous_representative_of_shrinking_intervals volume (ball center innerRadius) isOpen_ball
      limit (quarterRadius innerRadius) (quarterRadius_pos hinnerRadius) hradiiLimit
      uniformBound rate huniformBound hrate.le hrateSmall hintervals
  have hlimitRange := ae_interval_of_weak_L2_limit_variable_bounds
    (fun number => graphs number 0) limit (fun _ => lower) (fun _ => upper) lower upper
    tendsto_const_nhds tendsto_const_nhds hrange hweakLimit
  have hrepRange : ∀ point ∈ ball center innerRadius, lower ≤ representative point ∧ representative point ≤ upper := by
    have hclamp : (fun point => max lower (min upper (representative point)))
        =ᵐ[volume.restrict (ball center innerRadius)] representative := by
      filter_upwards [hequal, ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (show innerRadius ≤ radius by dsimp only [innerRadius]; linarith)) hlimitRange]
        with point hequal hpoint
      rw [hequal, min_eq_right hpoint.2, max_eq_right hpoint.1]
    have heqOn := Measure.eqOn_open_of_ae_eq hclamp isOpen_ball
      (continuous_max.comp_continuousOn (continuousOn_const.prodMk (continuous_min.comp_continuousOn (continuousOn_const.prodMk hcontinuous)))) hcontinuous
    intro point hpoint
    have hlower : lower ≤ max lower (min upper (representative point)) := le_max_left _ _
    have hupper : max lower (min upper (representative point)) ≤ upper :=
      max_le horder (min_le_left _ _)
    have same : max lower (min upper (representative point)) = representative point := heqOn hpoint
    rw [same] at hlower hupper
    exact ⟨hlower, hupper⟩
  obtain ⟨exponent, hexponent, constant, hconstant, hholder⟩ :=
    holder_bound_of_geometric_modulus hinnerRadius (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1) hrate hrateSmall huniformBound (sub_nonneg.mpr horder)
      (fun x hx y hy => abs_le.mpr ⟨by linarith [(hrepRange x hx).2, (hrepRange y hy).1],
        by linarith [(hrepRange x hx).1, (hrepRange y hy).2]⟩)
      (fun x hx y hy index hdist => hmodulus x hx index y hy hdist)
  exact ⟨representative, hcontinuous, hequal, exponent, hexponent, constant, hconstant, hholder⟩

end

end JSPPenrose.DeGiorgi
