module

public import JSPPenrose.ScaleUniformSupersolution

/-! Positive value normalization preserves the common spatial positivity constants. -/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section
open TopologicalSpace
open scoped ENNReal NNReal
local instance phaseCoercionSupersolutionAmplitude {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} : CoeFun (EllipticPdes.testFunctions Ω) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨fun t => t.val⟩

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

private theorem scaled_supersolution_data
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (graph : H1amb region)
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hflux : flux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) + forcing point)
    (hweak : ∀ test : EllipticPdes.testFunctions region, (∀ point, 0 ≤ test point) →
      0 ≤ ∫ point in region, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point))
    (scalar : ℝ) (hscalar : 0 ≤ scalar) :
    ((scalar • flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
      =ᵐ[volume.restrict region] fun point =>
        coefficient point (vectorOfClasses (fun index => (scalar • graph) index.succ) point) +
          (scalar • forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2
            (volume.restrict region)) point) ∧
    (∀ test : EllipticPdes.testFunctions region, (∀ point, 0 ≤ test point) →
      0 ≤ ∫ point in region,
        inner ℝ ((scalar • flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2
          (volume.restrict region)) point)
          (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) := by
  have hgradient : vectorOfClasses (fun index => (scalar • graph) index.succ) =
      scalar • vectorOfClasses (fun index => graph index.succ) := by
    simpa only [PiLp.smul_apply] using vectorOfClasses_smul scalar (fun index => graph index.succ)
  constructor
  · rw [hgradient]
    filter_upwards [Lp.coeFn_smul scalar flux, Lp.coeFn_smul scalar forcing,
      Lp.coeFn_smul scalar (vectorOfClasses (fun index => graph index.succ)), hflux]
      with point hscaledFlux hscaledForcing hscaledGradient hpoint
    rw [hscaledFlux, hscaledForcing, hscaledGradient]
    simp only [Pi.smul_apply]
    rw [hpoint, map_smul, smul_add]
  · intro test htest
    have hidentity :
        (∫ point in region,
          inner ℝ ((scalar • flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2
            (volume.restrict region)) point)
            (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
          scalar * ∫ point in region, inner ℝ (flux point)
            (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul scalar flux] with point hpoint
      rw [hpoint, Pi.smul_apply, real_inner_smul_left]
    rw [hidentity]
    exact mul_nonneg hscalar (hweak test htest)

theorem exists_scale_uniform_supersolution_level
    (ellipticity coefficientBound positiveMass : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hmass : 0 < positiveMass) :
    ∃ sourceThreshold > 0, ∃ reduction > 0, reduction < 1 ∧
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (scale level : ℝ),
        0 < scale → 0 < level →
        ∀ graph : H1amb (ball center scale), graph ∈ W12 (ball center scale) →
        ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center scale))),
        (∀ᵐ point ∂volume.restrict (ball center scale), ∀ vector,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
        (∀ᵐ point ∂volume.restrict (ball center scale), ‖coefficient point‖ ≤ coefficientBound) →
        (flux =ᵐ[volume.restrict (ball center scale)] fun point =>
          coefficient point (vectorOfClasses (fun index => graph index.succ) point) + forcing point) →
        (∀ test : EllipticPdes.testFunctions (ball center scale), (∀ point, 0 ≤ test point) →
          0 ≤ ∫ point in ball center scale, inner ℝ (flux point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) →
        MemLp forcing 6 (volume.restrict (ball center scale)) →
        scale ^ (1 / 2 : ℝ) * (eLpNorm forcing 6 (volume.restrict (ball center scale))).toReal ≤
          sourceThreshold * level →
        (∀ᵐ point ∂volume.restrict (ball center scale), 0 ≤ graph 0 point) →
        positiveMass * scale ^ (3 : ℕ) ≤
          (volume.restrict (ball center (scale / 2))).real {point | level ≤ graph 0 point} →
        ∀ᵐ point ∂volume.restrict (ball center (scale / 4)),
          level * reduction ≤ graph 0 point := by
  obtain ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, hunit⟩ :=
    exists_scale_uniform_supersolution_expansion ellipticity coefficientBound positiveMass
      hellipticity hcoefficientBound hmass
  refine ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, ?_⟩
  intro center scale level hscale hlevel graph hgraph coefficient flux forcing hcoercive hbound
    hflux hweak hforcing hforcingSmall hnonnegative hpositive
  let scaledGraph : H1amb (ball center scale) := level⁻¹ • graph
  let scaledFlux := level⁻¹ • flux
  let scaledForcing := level⁻¹ • forcing
  have hscaledGraph : scaledGraph ∈ W12 (ball center scale) :=
    (W12 _).smul_mem _ hgraph
  obtain ⟨hscaledFlux, hscaledWeak⟩ := scaled_supersolution_data graph coefficient flux forcing
    hflux hweak level⁻¹ (inv_nonneg.mpr hlevel.le)
  obtain ⟨hscaledSix, hscaledNorm⟩ := scaled_forcing_six forcing hforcing level⁻¹
  have hscaledSmall : scale ^ (1 / 2 : ℝ) *
      (eLpNorm scaledForcing 6 (volume.restrict (ball center scale))).toReal ≤ sourceThreshold := by
    rw [hscaledNorm, abs_of_pos (inv_pos.mpr hlevel)]
    calc
      _ = (scale ^ (1 / 2 : ℝ) *
          (eLpNorm forcing 6 (volume.restrict (ball center scale))).toReal) * level⁻¹ := by ring
      _ ≤ (sourceThreshold * level) * level⁻¹ :=
        mul_le_mul_of_nonneg_right hforcingSmall (inv_nonneg.mpr hlevel.le)
      _ = sourceThreshold := by field_simp [hlevel.ne']
  have hscaledValue : (scaledGraph 0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (ball center scale)] fun point => level⁻¹ * graph 0 point := by
    change ((level⁻¹ • graph 0 : L2D (ball center scale)) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (ball center scale)] _
    exact (Lp.coeFn_smul level⁻¹ (graph 0)).mono fun point hpoint => by
      simpa only [Pi.smul_apply, smul_eq_mul] using hpoint
  have hscaledNonnegative : ∀ᵐ point ∂volume.restrict (ball center scale),
      0 ≤ scaledGraph 0 point := by
    filter_upwards [hscaledValue, hnonnegative] with point hvalue hpoint
    rw [hvalue]
    exact mul_nonneg (inv_nonneg.mpr hlevel.le) hpoint
  have hphaseEquality :
      (volume.restrict (ball center (scale / 2))).real {point | 1 ≤ scaledGraph 0 point} =
        (volume.restrict (ball center (scale / 2))).real {point | level ≤ graph 0 point} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by linarith : scale / 2 ≤ scale)) hscaledValue] with point hpoint
    simp only [hpoint, ← div_eq_inv_mul]
    constructor
    · intro h
      simpa only [one_mul] using (le_div_iff₀ hlevel).mp h
    · intro h
      exact (le_div_iff₀ hlevel).mpr (by simpa only [one_mul] using h)
  have hscaledPositive : positiveMass * scale ^ (3 : ℕ) ≤
      (volume.restrict (ball center (scale / 2))).real {point | 1 ≤ scaledGraph 0 point} := by
    rw [hphaseEquality]
    exact hpositive
  have hresult := hunit center scale hscale scaledGraph hscaledGraph coefficient scaledFlux
    scaledForcing hcoercive hbound hscaledFlux hscaledWeak hscaledSix hscaledSmall
    hscaledNonnegative hscaledPositive
  filter_upwards [hresult, ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by linarith : scale / 4 ≤ scale)) hscaledValue] with point hpoint hvalue
  rw [hvalue, ← div_eq_inv_mul] at hpoint
  simpa only [mul_comm] using (le_div_iff₀ hlevel).mp hpoint

theorem exists_scale_uniform_small_phase
    (ellipticity coefficientBound positiveMass : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hmass : 0 < positiveMass) :
    ∃ sourceThreshold > 0, ∃ reduction > 0, reduction < 1 ∧
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (scale level : ℝ),
        0 < scale → 0 < level →
        ∀ graph : H1amb (ball center scale), graph ∈ W12 (ball center scale) →
        ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center scale))),
        (∀ᵐ point ∂volume.restrict (ball center scale), ∀ vector,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
        (∀ᵐ point ∂volume.restrict (ball center scale), ‖coefficient point‖ ≤ coefficientBound) →
        (flux =ᵐ[volume.restrict (ball center scale)] fun point =>
          coefficient point (vectorOfClasses (fun index => graph index.succ) point) + forcing point) →
        (∀ test : EllipticPdes.testFunctions (ball center scale), (∀ point, 0 ≤ test point) →
          0 ≤ ∫ point in ball center scale, inner ℝ (flux point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) →
        MemLp forcing 6 (volume.restrict (ball center scale)) →
        scale ^ (1 / 2 : ℝ) * (eLpNorm forcing 6 (volume.restrict (ball center scale))).toReal ≤
          sourceThreshold * level →
        (∀ᵐ point ∂volume.restrict (ball center scale), 0 ≤ graph 0 point) →
        (¬ ∀ᵐ point ∂volume.restrict (ball center (scale / 4)),
          level * reduction ≤ graph 0 point) →
        (volume.restrict (ball center (scale / 2))).real {point | level ≤ graph 0 point} <
          positiveMass * scale ^ (3 : ℕ) := by
  obtain ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, hpositivity⟩ :=
    exists_scale_uniform_supersolution_level ellipticity coefficientBound positiveMass
      hellipticity hcoefficientBound hmass
  refine ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, ?_⟩
  intro center scale level hscale hlevel graph hgraph coefficient flux forcing hcoercive hbound
    hflux hweak hforcing hforcingSmall hnonnegative hfailure
  apply lt_of_not_ge
  intro hlarge
  exact hfailure (hpositivity center scale level hscale hlevel graph hgraph coefficient flux forcing
    hcoercive hbound hflux hweak hforcing hforcingSmall hnonnegative hlarge)

end

end JSPPenrose.DeGiorgi
