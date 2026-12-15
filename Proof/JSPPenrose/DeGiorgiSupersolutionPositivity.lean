module

public import JSPPenrose.DeGiorgiSubsolutionOscillation
public import JSPPenrose.LocalAffineGraph

/-! A positive phase forces a uniform interior lower bound for a nonnegative supersolution. -/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section
open TopologicalSpace
open scoped ENNReal NNReal
local instance phaseCoercionDeGiorgiSupersolutionPositivity {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} : CoeFun (EllipticPdes.testFunctions Ω) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨fun t => t.val⟩

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_supersolution_expansion_of_positivity
    (center : EuclideanSpace ℝ (Fin 3))
    (innerRadius phaseRadius graphRadius outerRadius ellipticity coefficientBound positiveMass : ℝ)
    (hinner : 0 ≤ innerRadius) (hphase : innerRadius < phaseRadius)
    (hgraph : phaseRadius < graphRadius) (houter : graphRadius < outerRadius)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hmass : 0 < positiveMass) :
    ∃ reduction > 0, reduction < 1 ∧
      ∀ (graph : H1amb (ball center outerRadius)), graph ∈ W12 (ball center outerRadius) →
      ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (flux : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center outerRadius))),
      (∀ᵐ point ∂volume.restrict (ball center outerRadius), ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      (∀ᵐ point ∂volume.restrict (ball center outerRadius), ‖coefficient point‖ ≤ coefficientBound) →
      (flux =ᵐ[volume.restrict (ball center outerRadius)] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point)) →
      (∀ test : EllipticPdes.testFunctions (ball center outerRadius),
        (∀ point, 0 ≤ test point) →
        0 ≤ ∫ point in ball center outerRadius, inner ℝ (flux point)
          (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) →
      (∀ᵐ point ∂volume.restrict (ball center outerRadius), 0 ≤ graph 0 point) →
      positiveMass ≤ (volume.restrict (ball center phaseRadius)).real {point | 1 ≤ graph 0 point} →
      ∀ᵐ point ∂volume.restrict (ball center innerRadius), reduction ≤ graph 0 point := by
  let _ : IsFiniteMeasure (volume.restrict (ball center outerRadius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, hreduce⟩ :=
    exists_subsolution_upper_oscillation_reduction center innerRadius phaseRadius graphRadius
      outerRadius ellipticity coefficientBound positiveMass hinner hphase hgraph houter
      hellipticity hcoefficientBound hmass
  refine ⟨reduction, hreduction, hsmall, ?_⟩
  intro graph hgraphMember coefficient flux hcoercive hbound hflux hweak hnonnegative hpositive
  let complement := affineGraph graph (-1) 1
  have hcomplement : complement ∈ W12 (ball center outerRadius) :=
    affineGraph_mem_W12 isOpen_ball hgraphMember (-1) 1
  have hcomplementValue : (complement 0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (ball center outerRadius)] fun point => 1 - graph 0 point := by
    filter_upwards [affineGraph_zero_ae graph (-1) 1] with point hpoint
    change affineGraph graph (-1) 1 0 point = _
    rw [hpoint]
    ring
  have hcomplementGradient : vectorOfClasses (fun index => complement index.succ) =
      (-1 : ℝ) • vectorOfClasses (fun index => graph index.succ) := by
    simp only [complement, affineGraph_successor]
    exact vectorOfClasses_smul (-1) _
  let negativeFlux := (-1 : ℝ) • flux
  let zeroForcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center outerRadius)) := 0
  have hnegativeFlux : negativeFlux =ᵐ[volume.restrict (ball center outerRadius)] fun point =>
      coefficient point (vectorOfClasses (fun index => complement index.succ) point) - zeroForcing point := by
    rw [hcomplementGradient]
    filter_upwards [Lp.coeFn_smul (-1 : ℝ) flux,
      Lp.coeFn_smul (-1 : ℝ) (vectorOfClasses (fun index => graph index.succ)),
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center outerRadius)), hflux]
      with point hfluxAt hgradientAt hzeroAt hpoint
    change ((-1 : ℝ) • flux) point = _
    rw [hfluxAt, hgradientAt, hzeroAt]
    simp only [Pi.smul_apply, Pi.zero_apply, sub_zero]
    rw [hpoint, map_smul]
  have hnegativeWeak (test : H01 (ball center outerRadius))
      (htest : ∀ᵐ point ∂volume.restrict (ball center outerRadius),
        0 ≤ (test : H1amb (ball center outerRadius)) 0 point) :
      inner ℝ negativeFlux
        (vectorOfClasses (fun index => (test : H1amb (ball center outerRadius)) index.succ)) ≤ 0 := by
    have h := coordinate_flux_inequality_of_nonnegative_test isOpen_ball flux hweak test htest
    change inner ℝ ((-1 : ℝ) • flux)
      (vectorOfClasses (fun index => (test : H1amb (ball center outerRadius)) index.succ)) ≤ 0
    rw [real_inner_smul_left]
    linarith only [h]
  have hzeroMem : MemLp zeroForcing 6 (volume.restrict (ball center outerRadius)) :=
    MemLp.ae_eq (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (ball center outerRadius))).symm MemLp.zero
  have hzeroNorm : (eLpNorm zeroForcing 6 (volume.restrict (ball center outerRadius))).toReal = 0 := by
    rw [eLpNorm_congr_ae (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (ball center outerRadius))), eLpNorm_zero, ENNReal.toReal_zero]
  have hupper : ∀ᵐ point ∂volume.restrict (ball center outerRadius), complement 0 point ≤ 1 := by
    filter_upwards [hcomplementValue, hnonnegative] with point hvalue hpoint
    rw [hvalue]
    linarith
  have hmeasure : (volume.restrict (ball center phaseRadius)).real {point | complement 0 point ≤ 0} =
      (volume.restrict (ball center phaseRadius)).real {point | 1 ≤ graph 0 point} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (hgraph.trans houter).le) hcomplementValue] with point hpoint
    simp only [hpoint]
    constructor <;> intro h <;> linarith
  have hphaseMass : positiveMass ≤
      (volume.restrict (ball center phaseRadius)).real {point | complement 0 point ≤ 0} := by
    rw [hmeasure]
    exact hpositive
  have hresult := hreduce complement hcomplement coefficient negativeFlux zeroForcing
    hcoercive hbound hnegativeFlux hnegativeWeak hzeroMem
    (by rw [hzeroNorm]; exact hsourceThreshold.le) hupper hphaseMass
  filter_upwards [hresult, ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (hphase.trans (hgraph.trans houter)).le) hcomplementValue]
    with point hpoint hvalue
  rw [hvalue] at hpoint
  linarith

end

end JSPPenrose.DeGiorgi
