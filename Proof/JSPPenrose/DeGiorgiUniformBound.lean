module

public import JSPPenrose.DeGiorgiScaling

/-!
A single small-energy threshold controls every coefficient field with
the prescribed ellipticity and norm bounds. Scalar rescaling then gives
the same essential bound for all members of a translated family.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

private theorem positive_part_energy_le_sq_norm
    {region subset : Set (EuclideanSpace ℝ (Fin 3))}
    (value : L2D region) :
    (∫ point in subset, max (value point) 0 ^ 2 ∂volume.restrict region) ≤ ‖value‖ ^ 2 := by
  have hpoint (point : EuclideanSpace ℝ (Fin 3)) : max (value point) 0 ^ 2 ≤ value point ^ 2 := by
    by_cases hnonnegative : 0 ≤ value point
    · rw [max_eq_left hnonnegative]
    · rw [max_eq_right (le_of_not_ge hnonnegative), zero_pow two_ne_zero]
      exact sq_nonneg _
  have hfirst : (∫ point in subset, max (value point) 0 ^ 2 ∂volume.restrict region) ≤
      ∫ point in subset, value point ^ 2 ∂volume.restrict region :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((Lp.memLp value).integrable_sq.mono_measure (Measure.restrict_le_self (s := subset)))
      (Eventually.of_forall hpoint)
  rw [L2.norm_sq_eq_integral_sq]
  exact hfirst.trans (setIntegral_le_integral (Lp.memLp value).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _))

theorem uniform_essential_bound
    {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (center : EuclideanSpace ℝ (Fin 3)) (innerRadius outerRadius : ℝ)
    (hinnerRadius : 0 ≤ innerRadius) (hradii : innerRadius < outerRadius)
    (hball : ball center outerRadius ⊆ region) :
    ∃ threshold > (0 : ℝ), ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (graph : H1amb region), graph ∈ W12 region →
      ∀ (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict region)),
      (∀ᵐ point ∂volume.restrict region, ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      (∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound) →
      (flux =ᵐ[volume.restrict region] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
      (∀ test : H01 region,
        inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0) →
      MemLp forcing 6 (volume.restrict region) →
      ∀ amplitude : ℝ, 0 < amplitude →
        (eLpNorm forcing 6 (volume.restrict region)).toReal ≤ amplitude →
        ‖graph 0‖ ^ 2 ≤ threshold * amplitude ^ 2 →
        ∀ᵐ point ∂volume.restrict (ball center innerRadius), |graph 0 point| ≤ amplitude := by
  obtain ⟨threshold, hthreshold, hestimate⟩ := exists_uniform_small_energy_essential_upper_bound
    hregion ellipticity coefficientBound hellipticity hcoefficientBound center innerRadius outerRadius
    hinnerRadius hradii hball
  refine ⟨threshold, hthreshold, ?_⟩
  intro coefficient graph hgraph flux forcing hcoercive hbound hflux hweak hforcing
    amplitude hamplitude hforcingBound hvalueBound
  have hupper (scalar : ℝ) (hscalar : |scalar| = 1) :
      ∀ᵐ point ∂volume.restrict (ball center innerRadius), scalar * graph 0 point ≤ amplitude := by
    let scale := scalar * amplitude⁻¹
    let scaledGraph : H1amb region := scale • graph
    let scaledFlux := scale • flux
    let scaledForcing := scale • forcing
    have hscale : |scale| = amplitude⁻¹ := by
      rw [abs_mul, hscalar, one_mul, abs_of_pos (inv_pos.mpr hamplitude)]
    have hscaledGraph : scaledGraph ∈ W12 region := (W12 region).smul_mem _ hgraph
    obtain ⟨hscaledFlux, hscaledWeak⟩ := scaled_weak_equation graph coefficient flux forcing hflux hweak scale
    obtain ⟨hscaledForcing, hscaledNorm⟩ := scaled_forcing_six forcing hforcing scale
    have hnormalized : (eLpNorm scaledForcing 6 (volume.restrict region)).toReal ≤ 1 := by
      rw [hscaledNorm, hscale]
      exact (mul_le_mul_of_nonneg_left hforcingBound (inv_pos.mpr hamplitude).le).trans_eq
        (inv_mul_cancel₀ hamplitude.ne')
    have hvalueNorm : ‖scaledGraph 0‖ ^ 2 ≤ threshold := by
      change ‖scale • graph 0‖ ^ 2 ≤ threshold
      rw [norm_smul, Real.norm_eq_abs, hscale, mul_pow]
      calc
        amplitude⁻¹ ^ 2 * ‖graph 0‖ ^ 2 ≤
            amplitude⁻¹ ^ 2 * (threshold * amplitude ^ 2) :=
          mul_le_mul_of_nonneg_left hvalueBound (sq_nonneg _)
        _ = threshold := by field_simp [hamplitude.ne']
    have hinitial : (∫ point in ball center outerRadius,
        max (scaledGraph 0 point - 0) 0 ^ 2 ∂volume.restrict region) ≤ threshold := by
      simp only [sub_zero]
      exact (positive_part_energy_le_sq_norm (scaledGraph 0)).trans hvalueNorm
    have hsmall := hestimate coefficient scaledGraph hscaledGraph scaledFlux scaledForcing
      hcoercive hbound hscaledFlux hscaledWeak hscaledForcing hnormalized 0 hinitial
    have hscaledValue : (scaledGraph 0 : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict region] fun point => (scalar * graph 0 point) / amplitude := by
      change ((scale • graph 0 : L2D region) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[_] _
      filter_upwards [Lp.coeFn_smul scale (graph 0)] with point hpoint
      rw [hpoint]
      change scale * graph 0 point = _
      dsimp only [scale]
      ring
    have hvalueInner := ae_mono
      (Measure.restrict_mono ((ball_subset_ball hradii.le).trans hball) le_rfl) hscaledValue
    filter_upwards [hsmall, hvalueInner] with point hpoint hvalue
    rw [hvalue] at hpoint
    have hdiv : (scalar * graph 0 point) / amplitude ≤ 1 := by
      simpa only [zero_add] using hpoint
    simpa only [one_mul] using (div_le_iff₀ hamplitude).mp hdiv
  filter_upwards [hupper 1 (by norm_num), hupper (-1) (by norm_num)] with point hfirst hsecond
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end JSPPenrose.DeGiorgi
