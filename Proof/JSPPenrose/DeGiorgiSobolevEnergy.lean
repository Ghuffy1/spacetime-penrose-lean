module

public import JSPPenrose.DeGiorgiEnergy
public import JSPPenrose.DeGiorgiSobolev

/-!
The measurable-coefficient truncation energy controls the L6 norm
of the actual cutoff positive part in dimension three.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem cutoff_gradient_ae
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hcutoff : IsTestFn region cutoff) (graph : H1amb region) :
    vectorOfClasses (fun index => cutoffMul hcutoff graph index.succ) =ᵐ[volume.restrict region]
      fun point => cutoff point • vectorOfClasses (fun index => graph index.succ) point +
        graph 0 point • gradient cutoff point := by
  have hpartial (point : EuclideanSpace ℝ (Fin dimension)) (index : Fin dimension) :
      partialD index cutoff point = gradient cutoff point index := by
    simpa only [partialD, EuclideanSpace.inner_single_left, map_one, one_mul] using
      (EllipticPdes.inner_gradient_right cutoff point (EuclideanSpace.single index 1)).symm
  filter_upwards [vectorOfClasses_ae (fun index => cutoffMul hcutoff graph index.succ),
    vectorOfClasses_ae (fun index => graph index.succ),
    ae_all_iff.mpr (fun index => cutoffMul_succ_ae hcutoff graph index)]
    with point hcut hraw hcomponent
  rw [hcut, hraw]
  ext index
  change cutoffMul hcutoff graph index.succ point = _
  rw [hcomponent index]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpartial]
  ring

theorem exists_truncated_six_energy
    {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict region))
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂volume.restrict region, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (hbound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound)
    (hflux : flux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 region,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0)
    (level : ℝ) {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcutoff : IsTestFn region cutoff) :
    ∃ test : H01 region,
      ((test : H1amb region) 0 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict region]
        (fun point => cutoff point * max (graph 0 point - level) 0) ∧
      MemLp ((test : H1amb region) 0) 6 (volume.restrict region) ∧
      (eLpNorm ((test : H1amb region) 0) 6 (volume.restrict region)).toReal ^ 2 ≤
        6 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2 *
          ((2 / ellipticity * (4 * coefficientBound ^ 2 / ellipticity + 1) + 1) *
            (∫ point in region, max (graph 0 point - level) 0 ^ 2 * ‖gradient cutoff point‖ ^ 2) +
          (2 / ellipticity * (1 / ellipticity + 1)) *
            (∫ point in region, cutoff point ^ 2 *
              (if level < graph 0 point then ‖forcing point‖ ^ 2 else 0))) := by
  obtain ⟨truncated, htruncated, hvalue, hgradient⟩ :=
    exists_local_positive_part hregion graph hgraph level
  let test : H01 region := ⟨cutoffMul hcutoff truncated,
    cutoffMul_mem_H01_of_mem_W12 hregion hcutoff htruncated⟩
  let rawGradient := vectorOfClasses (fun index => graph index.succ)
  let truncatedGradient := vectorOfClasses (fun index => truncated index.succ)
  let testGradient := vectorOfClasses (fun index => (test : H1amb region) index.succ)
  have htruncatedGradient : truncatedGradient =ᵐ[volume.restrict region]
      fun point => if level < graph 0 point then rawGradient point else 0 := by
    filter_upwards [vectorOfClasses_ae (fun index => truncated index.succ),
      vectorOfClasses_ae (fun index => graph index.succ), ae_all_iff.mpr hgradient]
      with point htrunc hraw hpart
    rw [htrunc, hraw]
    ext index
    change truncated index.succ point = _
    rw [hpart index]
    split_ifs <;> rfl
  have htestValue : ((test : H1amb region) 0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict region] fun point => cutoff point * max (graph 0 point - level) 0 := by
    filter_upwards [cutoffMul_zero_ae hcutoff truncated, hvalue] with point htest htruncated
    rw [htest, htruncated]
  refine ⟨test, htestValue, (h01_six_bound hregion.measurableSet test).1, ?_⟩
  have htestGradient := cutoff_gradient_ae hcutoff truncated
  have hgradientContinuous : Continuous (gradient cutoff) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hcutoff.contDiff.continuous_fderiv (by simp))
  have hgradientCompact : HasCompactSupport (gradient cutoff) :=
    (hcutoff.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm) (map_zero _)
  obtain ⟨gradientBound, hgradientBound⟩ := hgradientCompact.exists_bound_of_continuous hgradientContinuous
  have hgradientMem : MemLp (gradient cutoff) ⊤ (volume.restrict region) :=
    memLp_top_of_bound hgradientContinuous.aestronglyMeasurable gradientBound
      (Eventually.of_forall hgradientBound)
  have hcutoffMem : MemLp cutoff ⊤ (volume.restrict region) :=
    memLp_top_of_bound hcutoff.continuous.aestronglyMeasurable hcutoff.supNorm
      (Eventually.of_forall fun point => by
        simpa only [Real.norm_eq_abs] using hcutoff.abs_le_supNorm point)
  have hfirst : MemLp (fun point => cutoff point • truncatedGradient point) 2
      (volume.restrict region) := hcutoffMem.smul (Lp.memLp truncatedGradient)
  have hsecond : MemLp (fun point => truncated 0 point • gradient cutoff point) 2
      (volume.restrict region) := (Lp.memLp (truncated 0)).smul hgradientMem
  have hfirstInt := (memLp_two_iff_integrable_sq_norm hfirst.aestronglyMeasurable).mp hfirst
  have hsecondInt := (memLp_two_iff_integrable_sq_norm hsecond.aestronglyMeasurable).mp hsecond
  have htestInt := (memLp_two_iff_integrable_sq_norm (Lp.memLp testGradient).aestronglyMeasurable).mp
    (Lp.memLp testGradient)
  have hgradientEnergy : (∫ point in region, ‖testGradient point‖ ^ 2) ≤
      2 * (∫ point in region, cutoff point ^ 2 * ‖truncatedGradient point‖ ^ 2) +
      2 * (∫ point in region, truncated 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2) := by
    have hestimate := integral_mono_ae htestInt
      ((hfirstInt.const_mul 2).add (hsecondInt.const_mul 2)) (by
        filter_upwards [htestGradient] with point hpoint
        change testGradient point = _ at hpoint
        change ‖testGradient point‖ ^ 2 ≤
          2 * ‖cutoff point • truncatedGradient point‖ ^ 2 +
            2 * ‖truncated 0 point • gradient cutoff point‖ ^ 2
        rw [hpoint]
        have hnorm := norm_add_le (cutoff point • truncatedGradient point)
          (truncated 0 point • gradient cutoff point)
        have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        nlinarith only [hsquare, sq_nonneg (‖cutoff point • truncatedGradient point‖ -
          ‖truncated 0 point • gradient cutoff point‖)])
    rw [integral_add' (hfirstInt.const_mul 2) (hsecondInt.const_mul 2)] at hestimate
    simpa only [integral_const_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hestimate
  have hfirstEqual : (∫ point in region, cutoff point ^ 2 * ‖truncatedGradient point‖ ^ 2) =
      ∫ point in region, cutoff point ^ 2 *
        (if level < graph 0 point then ‖rawGradient point‖ ^ 2 else 0) := by
    apply integral_congr_ae
    filter_upwards [htruncatedGradient] with point hpoint
    rw [hpoint]
    split_ifs <;> simp
  have hsecondEqual : (∫ point in region, truncated 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2) =
      ∫ point in region, max (graph 0 point - level) 0 ^ 2 * ‖gradient cutoff point‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hvalue] with point hpoint
    rw [hpoint]
  rw [hfirstEqual, hsecondEqual] at hgradientEnergy
  have htruncationEnergy := truncated_energy hregion graph hgraph coefficient flux forcing
    ellipticity coefficientBound hellipticity hcoefficientBound hcoercive hbound hflux hweak level hcutoff
  have hsobolev := h01_six_vector_gradient_bound hregion.measurableSet test
  have hscaled := mul_le_mul_of_nonneg_left htruncationEnergy
    (by positivity : 0 ≤ 2 / ellipticity)
  have hfactor : (2 / ellipticity) * (ellipticity / 2) = 1 := by
    field_simp [hellipticity.ne']
  rw [← mul_assoc, hfactor, one_mul] at hscaled
  have henergy := mul_le_mul_of_nonneg_left hgradientEnergy
    (by positivity : 0 ≤ 3 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2)
  have hboundEnergy := mul_le_mul_of_nonneg_left hscaled
    (by positivity : 0 ≤ 6 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2)
  nlinarith [hsobolev, henergy, hboundEnergy]

end

end JSPPenrose.DeGiorgi
