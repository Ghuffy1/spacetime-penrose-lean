module

public import JSPPenrose.MorreyDirichletLevelBound
public import JSPPenrose.DirichletSourceLevelBound
public import JSPPenrose.DirichletPositiveSource
public import JSPPenrose.StampacchiaSobolevHeight

/-! A quantitative upper bound for the actual measurable-coefficient Dirichlet corrector. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology ENNReal RealInnerProductSpace

theorem dirichlet_upper_bound_of_weighted_sobolev
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict (ball center radius)))
    (coefficientBound : ℝ)
    (hcoefficientBound : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖coefficient point‖ ≤ coefficientBound)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ᵐ point ∂volume.restrict (ball center radius),
      ∀ vector : EuclideanSpace ℝ (Fin 3), ellipticity * ‖vector‖ ^ (2 : ℕ) ≤
        inner ℝ (coefficient point vector) vector)
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure measure]
    (habsolutelyContinuous : measure ≪ volume.restrict (ball center radius))
    (traceConstant : ℝ) (htraceConstant : 0 ≤ traceConstant)
    (htrace : ∀ function : H1Graph.H01 volume (ball center radius),
      (∫⁻ point, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
        ENNReal.ofReal (traceConstant * ‖function.val‖ ^ (2 : ℕ)))
    (sobolevConstant power massBound : ℝ)
    (hsobolevConstant : 0 < sobolevConstant) (hpower : 2 < power)
    (hmassBound : 0 < massBound) (hmass : measure.real univ ≤ massBound)
    (hsobolev : ∀ function : H1Graph.H01 volume (ball center radius),
      (∫⁻ point, ENNReal.ofReal (‖H1Graph.fnL function.val point‖ ^ power) ∂measure) ≤
        ENNReal.ofReal (sobolevConstant * ‖H1Graph.gradL function.val‖ ^ power))
    (function : H1Graph.H01 volume (ball center radius))
    (hequation : ∀ test : H1Graph.H01 volume (ball center radius),
      (∫ point in ball center radius, inner ℝ (coefficient point (H1Graph.gradL function.val point))
        (H1Graph.gradL test.val point)) = ∫ point, H1Graph.fnL test.val point ∂measure) :
    let height := (2 * (2 : ℝ) ^ (1 / (power - 2)) / ellipticity) *
      sobolevConstant ^ (2 / power) * massBound ^ (1 - 2 / power)
    0 < height ∧
      (∀ᵐ point ∂measure, H1Graph.fnL function.val point ≤ height) ∧
      (∀ᵐ point ∂volume.restrict (ball center radius), H1Graph.fnL function.val point ≤ height) := by
  let distribution := fun level : ℝ => measure.real {point | level < H1Graph.fnL function.val point}
  have hdistributionNonnegative : ∀ level ≥ 0, 0 ≤ distribution level :=
    fun _ _ => measureReal_nonneg
  have hdistributionMonotone : AntitoneOn distribution (Ici 0) := by
    intro lower hlower upper hupper hle
    exact measureReal_mono (fun point hp => lt_of_le_of_lt hle hp)
  have hstep (lower upper : ℝ) (hlower : 0 ≤ lower) (hlevels : lower < upper) :
      distribution upper ≤ (sobolevConstant ^ (2 / power) / ellipticity) ^ power *
        (upper - lower) ^ (-power) * distribution lower ^ (power - 1) :=
    dirichlet_superlevel_bound isOpen_ball coefficient hmeasurable coefficientBound hcoefficientBound
      ellipticity hellipticity hcoercive measure habsolutelyContinuous traceConstant htraceConstant htrace
      sobolevConstant power hsobolevConstant hpower hsobolev function hequation lower upper hlower hlevels
  have h := stampacchia_extinction_of_mass_bound distribution
    ((sobolevConstant ^ (2 / power) / ellipticity) ^ power) power (power - 1) massBound
    hdistributionNonnegative hdistributionMonotone (by positivity) (by linarith) (by linarith)
    hmassBound ((measureReal_mono (subset_univ _)).trans hmass) hstep
  have hheight := stampacchia_sobolev_height sobolevConstant ellipticity power massBound
    hsobolevConstant hellipticity hpower hmassBound
  dsimp only at h hheight ⊢
  have hexcess : power - 1 - 1 = power - 2 := by ring
  rw [hexcess, hheight] at h
  have hsourceLevel : measure
      {point | (2 * (2 : ℝ) ^ (1 / (power - 2)) / ellipticity) *
        sobolevConstant ^ (2 / power) * massBound ^ (1 - 2 / power) <
          H1Graph.fnL function.val point} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.2
  refine ⟨h.1, ?_, ?_⟩
  · apply ae_iff.mpr
    simpa only [not_le] using hsourceLevel
  · exact dirichlet_upper_bound_of_source_level_zero center radius coefficient hmeasurable
      coefficientBound hcoefficientBound ellipticity hellipticity hcoercive measure
      habsolutelyContinuous function hequation _ h.1.le hsourceLevel

end

end JSPPenrose
