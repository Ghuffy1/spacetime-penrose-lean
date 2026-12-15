module

public import JSPPenrose.NonnegativeH01Test
public import JSPPenrose.DeGiorgiEnergy

/-! Level energy inequalities from the original one-sided weak formulation. -/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section
open TopologicalSpace
open scoped ENNReal NNReal
local instance phaseCoercionDeGiorgiSubsolutionEnergy {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} : CoeFun (EllipticPdes.testFunctions Ω) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨fun t => t.val⟩

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem coordinate_flux_inequality_of_nonnegative_test
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : IsOpen region)
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hequation : ∀ test : EllipticPdes.testFunctions region, (∀ point, 0 ≤ test point) →
      0 ≤ ∫ point in region, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point))
    (test : H01 region)
    (hnonnegative : ∀ᵐ point ∂volume.restrict region, 0 ≤ (test : H1amb region) 0 point) :
    0 ≤ inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) := by
  let general := EllipticPdes.H1Graph.h01Equiv region test
  have hvalue : EllipticPdes.H1Graph.fnL general.val = (test : H1amb region) 0 :=
    EllipticPdes.H1Graph.fnL_h01Equiv region test
  have hnonnegativeGeneral : ∀ᵐ point ∂volume.restrict region,
      0 ≤ EllipticPdes.H1Graph.fnL general.val point := by
    rw [hvalue]
    exact hnonnegative
  have hresult := JSPPenrose.flux_inequality_of_nonnegative_H01_test
    hregion flux hequation general hnonnegativeGeneral
  have hgradient : vectorOfClasses (fun index => (test : H1amb region) index.succ) =
      EllipticPdes.H1Graph.gradL general.val := by
    have h := congrArg EllipticPdes.H1Graph.gradL
      ((EllipticPdes.H1Graph.h1Equiv region).symm_apply_apply general.val)
    rw [EllipticPdes.H1Graph.h1Equiv_h01Equiv] at h
    simpa only [EllipticPdes.H1Graph.h1Equiv_symm_apply,
      EllipticPdes.H1Graph.gradL_mk, vectorOfClasses] using h
  rw [hgradient]
  exact hresult

theorem subsolution_truncated_energy
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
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
      (∀ᵐ point ∂volume.restrict region, 0 ≤ (test : H1amb region) 0 point) →
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) ≤ 0)
    (level : ℝ) {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hcutoff : IsTestFn region cutoff) :
    ellipticity / 2 * (∫ point in region, cutoff point ^ 2 *
      (if level < graph 0 point then ‖vectorOfClasses (fun index => graph index.succ) point‖ ^ 2 else 0)) ≤
      (4 * coefficientBound ^ 2 / ellipticity + 1) *
        (∫ point in region, max (graph 0 point - level) 0 ^ 2 * ‖gradient cutoff point‖ ^ 2) +
      (1 / ellipticity + 1) * (∫ point in region, cutoff point ^ 2 *
        (if level < graph 0 point then ‖forcing point‖ ^ 2 else 0)) := by
  classical
  obtain ⟨truncated, htruncated, hvalue, hgradient⟩ :=
    exists_local_positive_part hregion graph hgraph level
  let originalGradient := vectorOfClasses (fun index => graph index.succ)
  let truncatedGradient := vectorOfClasses (fun index => truncated index.succ)
  let test : H01 region := ⟨cutoffMul (isTestFn_mul hcutoff hcutoff) truncated,
    cutoffMul_mem_H01_of_mem_W12 hregion (isTestFn_mul hcutoff hcutoff) htruncated⟩
  let testGradient := vectorOfClasses (fun index => (test : H1amb region) index.succ)
  have htruncatedGradient : truncatedGradient =ᵐ[volume.restrict region]
      fun point => if level < graph 0 point then originalGradient point else 0 := by
    filter_upwards [vectorOfClasses_ae (fun index => truncated index.succ),
      vectorOfClasses_ae (fun index => graph index.succ), ae_all_iff.mpr hgradient]
      with point htruncatedAt horiginalAt hgradAt
    dsimp only [truncatedGradient, originalGradient]
    rw [htruncatedAt, horiginalAt]
    ext index
    change truncated index.succ point = _
    rw [hgradAt index]
    split_ifs <;> rfl
  have htestGradient : testGradient =ᵐ[volume.restrict region] fun point =>
      cutoff point ^ 2 • truncatedGradient point +
        (2 * cutoff point * truncated 0 point) • gradient cutoff point := by
    have hcomponents : (fun index => (test : H1amb region) index.succ) = fun index =>
        mulTest (isTestFn_mul hcutoff hcutoff) (truncated index.succ) +
          mulTestPartial (isTestFn_mul hcutoff hcutoff) index (truncated 0) := by
      funext index
      simp only [test, cutoffMulOn_apply_succ]
    dsimp only [testGradient]
    rw [hcomponents]
    exact cutoff_gradient_pairing hcutoff (fun index => truncated index.succ) (truncated 0)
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
  obtain ⟨gradientBound, hgradientBound⟩ := hgradientSupport.exists_bound_of_continuous hgradientContinuous
  have hgradientMem : MemLp (gradient cutoff) ⊤ (volume.restrict region) :=
    memLp_top_of_bound hgradientContinuous.aestronglyMeasurable gradientBound
      (Eventually.of_forall hgradientBound)
  have hleftMem : MemLp (fun point => cutoff point • truncatedGradient point) 2
      (volume.restrict region) := hcutoffMem.smul (Lp.memLp truncatedGradient)
  have hleft : Integrable (fun point => cutoff point ^ 2 * ‖truncatedGradient point‖ ^ 2)
      (volume.restrict region) := by
    have h := (memLp_two_iff_integrable_sq_norm hleftMem.aestronglyMeasurable).mp hleftMem
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
  have hvalueMem : MemLp (fun point => truncated 0 point • gradient cutoff point) 2
      (volume.restrict region) := (Lp.memLp (truncated 0)).smul hgradientMem
  have hvalueIntegrable : Integrable (fun point => truncated 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2)
      (volume.restrict region) := by
    have h := (memLp_two_iff_integrable_sq_norm hvalueMem.aestronglyMeasurable).mp hvalueMem
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
  have hforcingMem : MemLp (fun point => if level < graph 0 point then forcing point else 0) 2
      (volume.restrict region) :=
    EllipticPdes.memLp_ite_lt_vec (Lp.memLp (graph 0)) (Lp.memLp forcing) level
  have hforcingCutoff : MemLp (fun point => cutoff point •
      (if level < graph 0 point then forcing point else 0)) 2 (volume.restrict region) :=
    hcutoffMem.smul hforcingMem
  have hforcingIntegrable : Integrable (fun point => cutoff point ^ 2 *
      (if level < graph 0 point then ‖forcing point‖ ^ 2 else 0)) (volume.restrict region) := by
    have h := (memLp_two_iff_integrable_sq_norm hforcingCutoff.aestronglyMeasurable).mp hforcingCutoff
    exact h.congr (Eventually.of_forall fun point => by
      change ‖cutoff point • (if level < graph 0 point then forcing point else 0)‖ ^ 2 =
        cutoff point ^ 2 * (if level < graph 0 point then ‖forcing point‖ ^ 2 else 0)
      split_ifs <;> simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])
  have hpointwise : ∀ᵐ point ∂volume.restrict region,
      ellipticity / 2 * (cutoff point ^ 2 * ‖truncatedGradient point‖ ^ 2) ≤
        inner ℝ (flux point) (testGradient point) +
        (4 * coefficientBound ^ 2 / ellipticity + 1) *
          (truncated 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2) +
        (1 / ellipticity + 1) * (cutoff point ^ 2 *
          (if level < graph 0 point then ‖forcing point‖ ^ 2 else 0)) := by
    filter_upwards [hcoercive, hbound, hflux, htruncatedGradient, htestGradient, hvalue]
      with point hcoerciveAt hboundAt hfluxAt htruncatedAt htestAt hvalueAt
    rw [htestAt, htruncatedAt, hvalueAt]
    by_cases habove : level < graph 0 point
    · simp only [habove, ↓reduceIte]
      rw [hfluxAt]
      simpa only [mul_assoc] using pointwise_truncated_energy (coefficient point)
        (originalGradient point) (forcing point) (gradient cutoff point) ellipticity coefficientBound
        (cutoff point) (max (graph 0 point - level) 0) hellipticity hcoefficientBound
        (hcoerciveAt _) hboundAt
    · have hvalueZero : max (graph 0 point - level) 0 = 0 := max_eq_right (by linarith)
      simp [habove, hvalueZero]
  have hvalueTerm := hvalueIntegrable.const_mul (4 * coefficientBound ^ 2 / ellipticity + 1)
  have hforcingTerm := hforcingIntegrable.const_mul (1 / ellipticity + 1)
  have hpairTerm := L2.integrable_inner (𝕜 := ℝ) flux testGradient
  have hintegral := integral_mono_ae (hleft.const_mul (ellipticity / 2))
    ((hpairTerm.add hvalueTerm).add hforcingTerm) hpointwise
  rw [integral_add' (hpairTerm.add hvalueTerm) hforcingTerm,
    integral_add' hpairTerm hvalueTerm] at hintegral
  have htestNonnegative : ∀ᵐ point ∂volume.restrict region,
      0 ≤ (test : H1amb region) 0 point := by
    filter_upwards [cutoffMul_zero_ae (isTestFn_mul hcutoff hcutoff) truncated, hvalue]
      with point htestAt hvalueAt
    change 0 ≤ cutoffMul (isTestFn_mul hcutoff hcutoff) truncated 0 point
    rw [htestAt, hvalueAt]
    simpa only [pow_two] using mul_nonneg (sq_nonneg (cutoff point)) (le_max_right _ _)
  have hpair : (∫ point in region, inner ℝ (flux point) (testGradient point)) ≤ 0 := by
    change inner ℝ flux testGradient ≤ 0
    exact hweak test htestNonnegative
  simp only [integral_const_mul] at hintegral
  have hleftEqual : (∫ point in region, cutoff point ^ 2 * ‖truncatedGradient point‖ ^ 2) =
      ∫ point in region, cutoff point ^ 2 *
        (if level < graph 0 point then ‖originalGradient point‖ ^ 2 else 0) := by
    apply integral_congr_ae
    filter_upwards [htruncatedGradient] with point hpoint
    rw [hpoint]
    split_ifs <;> simp
  have hvalueEqual : (∫ point in region, truncated 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2) =
      ∫ point in region, max (graph 0 point - level) 0 ^ 2 * ‖gradient cutoff point‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hvalue] with point hpoint
    rw [hpoint]
  rw [hleftEqual, hvalueEqual] at hintegral
  linarith only [hintegral, hpair]

theorem supersolution_lower_truncated_energy
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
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
    (hweak : ∀ test : EllipticPdes.testFunctions region, (∀ point, 0 ≤ test point) →
      0 ≤ ∫ point in region, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point))
    (level : ℝ) {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hcutoff : IsTestFn region cutoff) :
    ellipticity / 2 * (∫ point in region, cutoff point ^ 2 *
      (if graph 0 point < level then ‖vectorOfClasses (fun index => graph index.succ) point‖ ^ 2 else 0)) ≤
      (4 * coefficientBound ^ 2 / ellipticity + 1) *
        (∫ point in region, max (level - graph 0 point) 0 ^ 2 * ‖gradient cutoff point‖ ^ 2) +
      (1 / ellipticity + 1) * (∫ point in region, cutoff point ^ 2 *
        (if graph 0 point < level then ‖forcing point‖ ^ 2 else 0)) := by
  let negativeGraph : H1amb region := (-1 : ℝ) • graph
  let negativeFlux := (-1 : ℝ) • flux
  let negativeForcing := (-1 : ℝ) • forcing
  have hnegativeGraph : negativeGraph ∈ W12 region := (W12 region).smul_mem _ hgraph
  have hnegativeGradient : vectorOfClasses (fun index => negativeGraph index.succ) =
      (-1 : ℝ) • vectorOfClasses (fun index => graph index.succ) := by
    change (EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region)).symm
      ((-1 : ℝ) • WithLp.toLp 2 (fun index => graph index.succ)) = _
    exact map_smul _ _ _
  have hnegativeValue : (negativeGraph 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] fun point => -(graph 0 point) := by
    change (((-1 : ℝ) • graph 0 : L2D region) : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] _
    exact (Lp.coeFn_smul (-1 : ℝ) (graph 0)).mono fun point hpoint => by
      simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using hpoint
  have hnegativeFlux : negativeFlux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => negativeGraph index.succ) point) -
        negativeForcing point := by
    rw [hnegativeGradient]
    filter_upwards [Lp.coeFn_smul (-1 : ℝ) flux, Lp.coeFn_smul (-1 : ℝ) forcing,
      Lp.coeFn_smul (-1 : ℝ) (vectorOfClasses (fun index => graph index.succ)), hflux]
      with point hfluxAt hforcingAt hgradientAt hpoint
    rw [hfluxAt, hforcingAt, hgradientAt]
    simp only [Pi.smul_apply]
    rw [hpoint, map_smul, smul_sub]
  have hnegativeWeak (test : H01 region)
      (htest : ∀ᵐ point ∂volume.restrict region, 0 ≤ (test : H1amb region) 0 point) :
      inner ℝ negativeFlux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) ≤ 0 := by
    have h := coordinate_flux_inequality_of_nonnegative_test hregion flux hweak test htest
    change inner ℝ ((-1 : ℝ) • flux)
      (vectorOfClasses (fun index => (test : H1amb region) index.succ)) ≤ 0
    rw [real_inner_smul_left]
    linarith only [h]
  have henergy := subsolution_truncated_energy hregion negativeGraph hnegativeGraph coefficient
    negativeFlux negativeForcing ellipticity coefficientBound hellipticity hcoefficientBound
    hcoercive hbound hnegativeFlux hnegativeWeak (-level) hcutoff
  have hgradientNorm : ∀ᵐ point ∂volume.restrict region,
      ‖vectorOfClasses (fun index => negativeGraph index.succ) point‖ =
        ‖vectorOfClasses (fun index => graph index.succ) point‖ := by
    rw [hnegativeGradient]
    filter_upwards [Lp.coeFn_smul (-1 : ℝ) (vectorOfClasses (fun index => graph index.succ))]
      with point hpoint
    rw [hpoint]
    simp only [Pi.smul_apply, neg_one_smul, norm_neg]
  have hforcingNorm : ∀ᵐ point ∂volume.restrict region,
      ‖negativeForcing point‖ = ‖forcing point‖ := by
    filter_upwards [Lp.coeFn_smul (-1 : ℝ) forcing] with point hpoint
    change ‖((-1 : ℝ) • forcing) point‖ = _
    rw [hpoint]
    simp only [Pi.smul_apply, neg_one_smul, norm_neg]
  have hleft : (∫ point in region, cutoff point ^ 2 *
      (if -level < negativeGraph 0 point then
        ‖vectorOfClasses (fun index => negativeGraph index.succ) point‖ ^ 2 else 0)) =
      ∫ point in region, cutoff point ^ 2 *
        (if graph 0 point < level then ‖vectorOfClasses (fun index => graph index.succ) point‖ ^ 2 else 0) := by
    apply integral_congr_ae
    filter_upwards [hnegativeValue, hgradientNorm] with point hvalueAt hgradientAt
    rw [hvalueAt, hgradientAt]
    simp only [neg_lt_neg_iff]
  have hvalueIntegral : (∫ point in region, max (negativeGraph 0 point - -level) 0 ^ 2 *
      ‖gradient cutoff point‖ ^ 2) =
      ∫ point in region, max (level - graph 0 point) 0 ^ 2 * ‖gradient cutoff point‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hnegativeValue] with point hpoint
    rw [hpoint, show -(graph 0 point) - -level = level - graph 0 point from by ring]
  have hforcingIntegral : (∫ point in region, cutoff point ^ 2 *
      (if -level < negativeGraph 0 point then ‖negativeForcing point‖ ^ 2 else 0)) =
      ∫ point in region, cutoff point ^ 2 *
        (if graph 0 point < level then ‖forcing point‖ ^ 2 else 0) := by
    apply integral_congr_ae
    filter_upwards [hnegativeValue, hforcingNorm] with point hvalueAt hforcingAt
    rw [hvalueAt, hforcingAt]
    simp only [neg_lt_neg_iff]
  rw [hleft, hvalueIntegral, hforcingIntegral] at henergy
  exact henergy

end

end JSPPenrose.DeGiorgi
