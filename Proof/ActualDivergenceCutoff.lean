module

public import JSPPenrose.DeGiorgiEnergy
public import EllipticPdes.Regularity.CutoffTower

/-! The original weak divergence equation bounds cutoff gradient energy with a vector source. -/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem weak_divergence_cutoff_energy
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : IsOpen region) (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂volume.restrict region, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (hbound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound)
    (hflux : flux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 region,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0)
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ} (hcutoff : IsTestFn region cutoff) :
    ellipticity / 2 * (∫ point in region, cutoff point ^ 2 *
      ‖vectorOfClasses (fun index => graph index.succ) point‖ ^ 2) ≤
      (4 * coefficientBound ^ 2 / ellipticity + 1) *
        (∫ point in region, graph 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2) +
      (1 / ellipticity + 1) * (∫ point in region, cutoff point ^ 2 * ‖forcing point‖ ^ 2) := by
  let originalGradient := vectorOfClasses (fun index => graph index.succ)
  let test : H01 region := ⟨cutoffMul (isTestFn_mul hcutoff hcutoff) graph,
    cutoffMul_mem_H01_of_mem_W12 hregion (isTestFn_mul hcutoff hcutoff) hgraph⟩
  let testGradient := vectorOfClasses (fun index => (test : H1amb region) index.succ)
  have htestGradient : testGradient =ᵐ[volume.restrict region] fun point =>
      cutoff point ^ 2 • originalGradient point + (2 * cutoff point * graph 0 point) • gradient cutoff point := by
    have hcomponents : (fun index => (test : H1amb region) index.succ) = fun index =>
        mulTest (isTestFn_mul hcutoff hcutoff) (graph index.succ) +
          mulTestPartial (isTestFn_mul hcutoff hcutoff) index (graph 0) := by
      funext index
      simp only [test, cutoffMulOn_apply_succ]
    dsimp only [testGradient]
    rw [hcomponents]
    exact cutoff_gradient_pairing hcutoff (fun index => graph index.succ) (graph 0)
  have hcutoffMem : MemLp cutoff ⊤ (volume.restrict region) :=
    memLp_top_of_bound hcutoff.continuous.aestronglyMeasurable hcutoff.supNorm
      (Eventually.of_forall fun point => by
        simpa only [Real.norm_eq_abs] using hcutoff.abs_le_supNorm point)
  have hgradientContinuous : Continuous (gradient cutoff) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm.continuous.comp
      (hcutoff.contDiff.continuous_fderiv (by simp))
  have hgradientSupport : HasCompactSupport (gradient cutoff) :=
    (hcutoff.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm) (map_zero _)
  obtain ⟨gradientBound, hgradientBound⟩ :=
    hgradientSupport.exists_bound_of_continuous hgradientContinuous
  have hgradientMem : MemLp (gradient cutoff) ⊤ (volume.restrict region) :=
    memLp_top_of_bound hgradientContinuous.aestronglyMeasurable gradientBound
      (Eventually.of_forall hgradientBound)
  have hleftMem : MemLp (fun point => cutoff point • originalGradient point) 2
      (volume.restrict region) := hcutoffMem.smul (Lp.memLp originalGradient)
  have hleft : Integrable (fun point => cutoff point ^ 2 * ‖originalGradient point‖ ^ 2)
      (volume.restrict region) := by
    have h := (memLp_two_iff_integrable_sq_norm hleftMem.aestronglyMeasurable).mp hleftMem
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
  have hvalueMem : MemLp (fun point => graph 0 point • gradient cutoff point) 2
      (volume.restrict region) := (Lp.memLp (graph 0)).smul hgradientMem
  have hvalue : Integrable (fun point => graph 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2)
      (volume.restrict region) := by
    have h := (memLp_two_iff_integrable_sq_norm hvalueMem.aestronglyMeasurable).mp hvalueMem
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
  have hforcingMem : MemLp (fun point => cutoff point • forcing point) 2
      (volume.restrict region) := hcutoffMem.smul (Lp.memLp forcing)
  have hforcing : Integrable (fun point => cutoff point ^ 2 * ‖forcing point‖ ^ 2)
      (volume.restrict region) := by
    have h := (memLp_two_iff_integrable_sq_norm hforcingMem.aestronglyMeasurable).mp hforcingMem
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
  have hpointwise : ∀ᵐ point ∂volume.restrict region,
      ellipticity / 2 * (cutoff point ^ 2 * ‖originalGradient point‖ ^ 2) ≤
        inner ℝ (flux point) (testGradient point) +
        (4 * coefficientBound ^ 2 / ellipticity + 1) *
          (graph 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2) +
        (1 / ellipticity + 1) * (cutoff point ^ 2 * ‖forcing point‖ ^ 2) := by
    filter_upwards [hcoercive, hbound, hflux, htestGradient]
      with point hcoerciveAt hboundAt hfluxAt htestAt
    rw [htestAt, hfluxAt]
    simpa only [originalGradient, mul_assoc] using DeGiorgi.pointwise_truncated_energy (coefficient point) (originalGradient point)
      (forcing point) (gradient cutoff point) ellipticity coefficientBound (cutoff point)
      (graph 0 point) hellipticity hcoefficientBound (hcoerciveAt _) hboundAt
  have hpairTerm := L2.integrable_inner (𝕜 := ℝ) flux testGradient
  have hintegral := integral_mono_ae (hleft.const_mul (ellipticity / 2))
    ((hpairTerm.add (hvalue.const_mul (4 * coefficientBound ^ 2 / ellipticity + 1))).add
      (hforcing.const_mul (1 / ellipticity + 1))) hpointwise
  rw [integral_add' (hpairTerm.add (hvalue.const_mul (4 * coefficientBound ^ 2 / ellipticity + 1)))
      (hforcing.const_mul (1 / ellipticity + 1)),
    integral_add' hpairTerm (hvalue.const_mul (4 * coefficientBound ^ 2 / ellipticity + 1))] at hintegral
  have hpair : (∫ point in region, inner ℝ (flux point) (testGradient point)) = 0 := by
    change inner ℝ flux testGradient = 0
    exact hweak test
  simpa only [integral_const_mul, hpair, zero_add, originalGradient] using hintegral

end

end JSPPenrose.NonlinearEvans
