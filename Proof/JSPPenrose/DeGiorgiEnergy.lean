module

public import JSPPenrose.LocalPositivePartTest
public import JSPPenrose.ScalarEnergyEstimate

/-!
The truncation energy inequality for a measurable uniformly elliptic
matrix and a divergence-form forcing field. No coefficient derivative
or continuity hypothesis occurs in this calculation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem pointwise_truncated_energy
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (coefficient : V →L[ℝ] V) (gradient forcing cutoffGradient : V)
    (ellipticity coefficientBound cutoff value : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ellipticity * ‖gradient‖ ^ 2 ≤ inner ℝ (coefficient gradient) gradient)
    (hbound : ‖coefficient‖ ≤ coefficientBound) :
    ellipticity / 2 * (cutoff ^ 2 * ‖gradient‖ ^ 2) ≤
      inner ℝ (coefficient gradient - forcing)
        (cutoff ^ 2 • gradient + (2 * cutoff * value) • cutoffGradient) +
      (4 * coefficientBound ^ 2 / ellipticity + 1) * value ^ 2 * ‖cutoffGradient‖ ^ 2 +
      (1 / ellipticity + 1) * cutoff ^ 2 * ‖forcing‖ ^ 2 := by
  have hcross : -(2 * cutoff * value * inner ℝ (coefficient gradient) cutoffGradient) ≤
      2 * |cutoff| * |value| * coefficientBound * ‖gradient‖ * ‖cutoffGradient‖ := by
    calc
      _ ≤ |2 * cutoff * value * inner ℝ (coefficient gradient) cutoffGradient| := neg_le_abs _
      _ = 2 * |cutoff| * |value| * |inner ℝ (coefficient gradient) cutoffGradient| := by
        simp only [abs_mul, show |(2 : ℝ)| = 2 from by norm_num]
      _ ≤ 2 * |cutoff| * |value| * (‖coefficient gradient‖ * ‖cutoffGradient‖) := by
        gcongr
        exact abs_real_inner_le_norm _ _
      _ ≤ _ := by
        have hoperator := (coefficient.le_opNorm gradient).trans
          (mul_le_mul_of_nonneg_right hbound (norm_nonneg gradient))
        nlinarith [mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hoperator (norm_nonneg cutoffGradient))
          (show 0 ≤ 2 * |cutoff| * |value| by positivity)]
  have hforcing : cutoff ^ 2 * inner ℝ forcing gradient ≤
      cutoff ^ 2 * ‖forcing‖ * ‖gradient‖ := by
    exact (mul_le_mul_of_nonneg_left (real_inner_le_norm forcing gradient) (sq_nonneg cutoff)).trans_eq
      (by ring)
  have hforcingCross : 2 * cutoff * value * inner ℝ forcing cutoffGradient ≤
      2 * |cutoff| * |value| * ‖forcing‖ * ‖cutoffGradient‖ := by
    calc
      _ ≤ |2 * cutoff * value * inner ℝ forcing cutoffGradient| := le_abs_self _
      _ = 2 * |cutoff| * |value| * |inner ℝ forcing cutoffGradient| := by
        simp only [abs_mul, show |(2 : ℝ)| = 2 from by norm_num]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm forcing cutoffGradient)
          (show 0 ≤ 2 * |cutoff| * |value| by positivity)
        simpa only [mul_assoc] using h
  have hfirst := young_product_energy_bound hellipticity
    (|cutoff| * ‖gradient‖) (2 * coefficientBound * |value| * ‖cutoffGradient‖)
  have hsecond := young_product_energy_bound hellipticity
    (|cutoff| * ‖gradient‖) (|cutoff| * ‖forcing‖)
  have hthird := two_mul_le_add_sq (|value| * ‖cutoffGradient‖) (|cutoff| * ‖forcing‖)
  have hleading := mul_le_mul_of_nonneg_left hcoercive (sq_nonneg cutoff)
  rw [inner_sub_left, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  have hbudget :
      2 * |cutoff| * |value| * coefficientBound * ‖gradient‖ * ‖cutoffGradient‖ +
        cutoff ^ 2 * ‖forcing‖ * ‖gradient‖ +
        2 * |cutoff| * |value| * ‖forcing‖ * ‖cutoffGradient‖ ≤
      ellipticity / 2 * (cutoff ^ 2 * ‖gradient‖ ^ 2) +
        (4 * coefficientBound ^ 2 / ellipticity + 1) * value ^ 2 * ‖cutoffGradient‖ ^ 2 +
        (1 / ellipticity + 1) * cutoff ^ 2 * ‖forcing‖ ^ 2 := by
    convert add_le_add (add_le_add hfirst hsecond) hthird using 1 <;>
      simp only [mul_pow, ← sq_abs cutoff, ← sq_abs value] <;> ring
  nlinarith only [hbudget, hcross, hforcing, hforcingCross, hleading]

theorem truncated_energy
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
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0)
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
  have hpair : (∫ point in region, inner ℝ (flux point) (testGradient point)) = 0 := by
    change inner ℝ flux testGradient = 0
    exact hweak test
  simp only [integral_const_mul, hpair, zero_add] at hintegral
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
  exact hintegral

end

end JSPPenrose.DeGiorgi
