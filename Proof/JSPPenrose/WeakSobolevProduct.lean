module

public import JSPPenrose.WeakRegularizedSourceH1
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Basic.Real.ConjExponents

/-!
Products of unbounded weakly differentiable scalar functions. Symmetric
truncation gives bounded weakly differentiable approximants. Dominated
convergence passes their product rule to the original functions whenever
the three products in that rule are integrable.

The finite-measure L6/L2 corollary gives the product in L3 and its weak
derivative in L(3/2), with the corresponding Holder norm estimates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal

namespace JSPPenrose.WeakRegularizedSource

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

def symmetricTruncation (bound value : ℝ) : ℝ := max (-bound) (min bound value)

def symmetricTruncationDerivative (bound value : ℝ) (derivative : E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  if |value| ≤ bound then derivative else 0

theorem symmetricTruncation_formula (bound value : ℝ) (hbound : 0 ≤ bound) :
    symmetricTruncation bound value = value - max (value - bound) 0 + max (-value - bound) 0 := by
  by_cases hupper : value ≤ bound
  · by_cases hlower : -bound ≤ value
    · have hfirst : value - bound ≤ 0 := by linarith
      have hsecond : -value - bound ≤ 0 := by linarith
      simp [symmetricTruncation, min_eq_right hupper, max_eq_right hlower,
        max_eq_right hfirst, max_eq_right hsecond]
    · have hfirst : value - bound ≤ 0 := by linarith
      have hsecond : 0 ≤ -value - bound := by linarith
      simp only [symmetricTruncation, min_eq_right hupper,
        max_eq_left (le_of_not_ge hlower), max_eq_right hfirst, max_eq_left hsecond]
      ring
  · have hlower : -bound ≤ value := by linarith
    have hfirst : 0 ≤ value - bound := by linarith
    have hsecond : -value - bound ≤ 0 := by linarith
    simp only [symmetricTruncation, min_eq_left (le_of_not_ge hupper),
      max_eq_right (by linarith : -bound ≤ bound), max_eq_left hfirst, max_eq_right hsecond]
    ring

theorem symmetricTruncation_abs_le_bound (bound value : ℝ) (hbound : 0 ≤ bound) :
    |symmetricTruncation bound value| ≤ bound := by
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem symmetricTruncation_eq_self {bound value : ℝ} (hvalue : |value| ≤ bound) :
    symmetricTruncation bound value = value := by
  obtain ⟨hlower, hupper⟩ := abs_le.mp hvalue
  simp only [symmetricTruncation, min_eq_right hupper, max_eq_right hlower]

theorem symmetricTruncation_abs_le_self (bound value : ℝ) (hbound : 0 ≤ bound) :
    |symmetricTruncation bound value| ≤ |value| := by
  by_cases hvalue : |value| ≤ bound
  · rw [symmetricTruncation_eq_self hvalue]
  · exact (symmetricTruncation_abs_le_bound bound value hbound).trans (le_of_not_ge hvalue)

theorem symmetricTruncationDerivative_norm_le (bound value : ℝ) (derivative : E →L[ℝ] ℝ) :
    ‖symmetricTruncationDerivative bound value derivative‖ ≤ ‖derivative‖ := by
  unfold symmetricTruncationDerivative
  split_ifs <;> simp

theorem symmetricTruncationDerivative_formula
    (bound value : ℝ) (hbound : 0 ≤ bound) (derivative : E →L[ℝ] ℝ) :
    derivative - (if 0 < value - bound then derivative else 0) +
        (if 0 < -value - bound then -derivative else 0) =
      symmetricTruncationDerivative bound value derivative := by
  by_cases hupper : value ≤ bound
  · by_cases hlower : -bound ≤ value
    · have hfirst : ¬0 < value - bound := by linarith
      have hsecond : ¬0 < -value - bound := by linarith
      simp [hfirst, hsecond, symmetricTruncationDerivative, abs_le.mpr ⟨hlower, hupper⟩]
    · have hfirst : ¬0 < value - bound := by linarith
      have hsecond : 0 < -value - bound := by linarith
      have houtside : ¬|value| ≤ bound := fun h => hlower (abs_le.mp h).1
      simp [hfirst, hsecond, symmetricTruncationDerivative, houtside]
  · have hfirst : 0 < value - bound := by linarith
    have hsecond : ¬0 < -value - bound := by linarith
    have houtside : ¬|value| ≤ bound := fun h => hupper (abs_le.mp h).2
    simp [hfirst, hsecond, symmetricTruncationDerivative, houtside]

/-- The symmetric truncation has the original weak derivative on its
closed central interval and zero weak derivative outside it. -/
theorem weak_symmetricTruncation
    {u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hweak : EllipticPdes.HasWeakFDerivOn Ω u G μ)
    (bound : ℝ) (hbound : 0 ≤ bound) :
    EllipticPdes.HasWeakFDerivOn Ω (fun point => symmetricTruncation bound (u point))
      (fun point => symmetricTruncationDerivative bound (u point) (G point)) μ := by
  have h := (hweak.sub (hweak.sub_const bound).posPart).add
    (hweak.neg.sub_const bound).posPart
  refine h.congr_ae (Eventually.of_forall fun point => ?_)
    (Eventually.of_forall fun point => ?_)
  · simpa only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] using
      (symmetricTruncation_formula bound (u point) hbound).symm
  · simpa only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] using
      symmetricTruncationDerivative_formula bound (u point) hbound (G point)

theorem symmetricTruncation_eventually_eq (value : ℝ) :
    ∀ᶠ index : ℕ in atTop, symmetricTruncation (index : ℝ) value = value := by
  have hnat : Tendsto (fun index : ℕ => (index : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop |value|)] with index hindex
  exact symmetricTruncation_eq_self hindex

theorem symmetricTruncationDerivative_eventually_eq
    (value : ℝ) (derivative : E →L[ℝ] ℝ) :
    ∀ᶠ index : ℕ in atTop,
      symmetricTruncationDerivative (index : ℝ) value derivative = derivative := by
  have hnat : Tendsto (fun index : ℕ => (index : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop |value|)] with index hindex
  simp only [symmetricTruncationDerivative, ite_eq_left hindex]

/-- A dominated sequence of weak derivatives passes to its pointwise limit.
The function and derivative bounds are integrable on the open domain. -/
theorem weakFDerivOn_of_dominated_sequence
    {u : ℕ → E → ℝ} {G : ℕ → E → E →L[ℝ] ℝ}
    {limit : E → ℝ} {limitDerivative : E → E →L[ℝ] ℝ}
    (hweak : ∀ index, EllipticPdes.HasWeakFDerivOn Ω (u index) (G index) μ)
    (hlimitIntegrable : Integrable limit (μ.restrict Ω))
    (hderivativeIntegrable : Integrable limitDerivative (μ.restrict Ω))
    {functionBound derivativeBound : E → ℝ}
    (hfunctionBound : Integrable functionBound (μ.restrict Ω))
    (hderivativeBound : Integrable derivativeBound (μ.restrict Ω))
    (hfunctionNorm : ∀ index, ∀ᵐ point ∂μ.restrict Ω, ‖u index point‖ ≤ functionBound point)
    (hderivativeNorm : ∀ index, ∀ᵐ point ∂μ.restrict Ω, ‖G index point‖ ≤ derivativeBound point)
    (hfunctionLimit : ∀ᵐ point ∂μ.restrict Ω,
      Tendsto (fun index => u index point) atTop (𝓝 (limit point)))
    (hderivativeLimit : ∀ᵐ point ∂μ.restrict Ω,
      Tendsto (fun index => G index point) atTop (𝓝 (limitDerivative point))) :
    EllipticPdes.HasWeakFDerivOn Ω limit limitDerivative μ := by
  intro direction
  refine EllipticPdes.hasWeakLineDerivOn_iff.mpr
    ⟨locallyIntegrableOn_of_locallyIntegrable_restrict hlimitIntegrable.locallyIntegrable,
      locallyIntegrableOn_of_locallyIntegrable_restrict
        (hderivativeIntegrable.apply_continuousLinearMap direction).locallyIntegrable, ?_⟩
  intro test htest hsupport hsubset
  have hpartialContinuous : Continuous (fun point => fderiv ℝ test point direction) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpartialSupport : HasCompactSupport (fun point => fderiv ℝ test point direction) :=
    hsupport.fderiv_apply (𝕜 := ℝ) direction
  have hpartialSubset : tsupport (fun point => fderiv ℝ test point direction) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ direction).trans hsubset
  obtain ⟨partialBound, hpartialBound⟩ :=
    hpartialSupport.exists_bound_of_continuous hpartialContinuous
  obtain ⟨testBound, htestBound⟩ := hsupport.exists_bound_of_continuous htest.continuous
  have hpartialBoundNonneg : 0 ≤ partialBound := (norm_nonneg _).trans (hpartialBound 0)
  have htestBoundNonneg : 0 ≤ testBound := (norm_nonneg _).trans (htestBound 0)
  have hleft : Tendsto (fun index => ∫ point in Ω,
        fderiv ℝ test point direction • u index point ∂μ) atTop
      (𝓝 (∫ point in Ω, fderiv ℝ test point direction • limit point ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun point => partialBound * functionBound point)
    · intro index
      exact hpartialContinuous.aestronglyMeasurable.smul
        (hweak index 0).locallyIntegrableOn_fun.aestronglyMeasurable
    · exact hfunctionBound.const_mul partialBound
    · intro index
      filter_upwards [hfunctionNorm index] with point hp
      rw [norm_smul]
      exact mul_le_mul (hpartialBound point) hp (norm_nonneg _) hpartialBoundNonneg
    · filter_upwards [hfunctionLimit] with point hp
      exact tendsto_const_nhds.smul hp
  have hright : Tendsto (fun index => ∫ point in Ω,
        test point • G index point direction ∂μ) atTop
      (𝓝 (∫ point in Ω, test point • limitDerivative point direction ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun point => testBound * (derivativeBound point * ‖direction‖))
    · intro index
      exact htest.continuous.aestronglyMeasurable.smul
        (hweak index direction).locallyIntegrableOn.aestronglyMeasurable
    · exact (hderivativeBound.mul_const ‖direction‖).const_mul testBound
    · intro index
      filter_upwards [hderivativeNorm index] with point hp
      rw [norm_smul]
      exact mul_le_mul (htestBound point)
        (((G index point).le_opNorm direction).trans
          (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
        (norm_nonneg _) htestBoundNonneg
    · filter_upwards [hderivativeLimit] with point hp
      exact tendsto_const_nhds.smul
        (((ContinuousLinearMap.apply ℝ ℝ direction).continuous.tendsto
          (limitDerivative point)).comp hp)
  have hsetIntegral (function : E → ℝ) (hzero : ∀ point ∉ (Ω : Set E), function point = 0) :
      (∫ point, function point ∂μ) = ∫ point in Ω, function point ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have hpartialZero (point : E) (hp : point ∉ (Ω : Set E)) : fderiv ℝ test point direction = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun other => fderiv ℝ test other direction)
      (fun h => hp (hpartialSubset h))
  have htestZero (point : E) (hp : point ∉ (Ω : Set E)) : test point = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hp (hsubset h))
  have hidentity (index : ℕ) :
      (∫ point in Ω, fderiv ℝ test point direction • u index point ∂μ) =
        -(∫ point in Ω, test point • G index point direction ∂μ) := by
    have h := (hweak index direction).integral_eq htest hsupport hsubset
    rw [hsetIntegral _ (fun point hp => by rw [hpartialZero point hp, zero_smul]),
      hsetIntegral _ (fun point hp => by rw [htestZero point hp, zero_smul])] at h
    exact h
  have hlimitIdentity := tendsto_nhds_unique hleft (by simpa only [hidentity] using hright.neg)
  rw [hsetIntegral _ (fun point hp => by rw [hpartialZero point hp, zero_smul]),
    hsetIntegral _ (fun point hp => by rw [htestZero point hp, zero_smul])]
  exact hlimitIdentity

/-- Weak Leibniz rule under the actual integrability conditions of its
three products. No essential bound on either scalar factor is assumed. -/
theorem weak_mul_of_integrable_products
    {u v : E → ℝ} {G H : E → E →L[ℝ] ℝ}
    (hu : EllipticPdes.HasWeakFDerivOn Ω u G μ)
    (hv : EllipticPdes.HasWeakFDerivOn Ω v H μ)
    (huv : Integrable (fun point => u point * v point) (μ.restrict Ω))
    (huH : Integrable (fun point => u point • H point) (μ.restrict Ω))
    (hvG : Integrable (fun point => v point • G point) (μ.restrict Ω)) :
    EllipticPdes.HasWeakFDerivOn Ω (fun point => u point * v point)
      (fun point => u point • H point + v point • G point) μ := by
  let truncatedU (index : ℕ) (point : E) := symmetricTruncation (index : ℝ) (u point)
  let truncatedV (index : ℕ) (point : E) := symmetricTruncation (index : ℝ) (v point)
  let truncatedG (index : ℕ) (point : E) :=
    symmetricTruncationDerivative (index : ℝ) (u point) (G point)
  let truncatedH (index : ℕ) (point : E) :=
    symmetricTruncationDerivative (index : ℝ) (v point) (H point)
  have htruncated (index : ℕ) : EllipticPdes.HasWeakFDerivOn Ω
      (fun point => truncatedU index point * truncatedV index point)
      (fun point => truncatedU index point • truncatedH index point +
        truncatedV index point • truncatedG index point) μ :=
    weak_mul_of_bounded (weak_symmetricTruncation hu (index : ℝ) (by positivity))
      (weak_symmetricTruncation hv (index : ℝ) (by positivity))
      (Eventually.of_forall fun point => symmetricTruncation_abs_le_bound _ _ (by positivity))
      (Eventually.of_forall fun point => symmetricTruncation_abs_le_bound _ _ (by positivity))
  apply weakFDerivOn_of_dominated_sequence htruncated huv (huH.add hvG)
    huv.norm (huH.norm.add hvG.norm)
  · intro index
    filter_upwards with point
    change |symmetricTruncation (index : ℝ) (u point) * symmetricTruncation (index : ℝ) (v point)|
      ≤ |u point * v point|
    rw [abs_mul, abs_mul]
    exact mul_le_mul (symmetricTruncation_abs_le_self _ _ (by positivity))
      (symmetricTruncation_abs_le_self _ _ (by positivity)) (abs_nonneg _) (abs_nonneg _)
  · intro index
    filter_upwards with point
    apply (norm_add_le _ _).trans
    apply add_le_add
    · change ‖symmetricTruncation (index : ℝ) (u point) •
          symmetricTruncationDerivative (index : ℝ) (v point) (H point)‖ ≤ ‖u point • H point‖
      simp only [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (symmetricTruncation_abs_le_self _ _ (by positivity))
        (symmetricTruncationDerivative_norm_le _ _ _) (norm_nonneg _) (abs_nonneg _)
    · change ‖symmetricTruncation (index : ℝ) (v point) •
          symmetricTruncationDerivative (index : ℝ) (u point) (G point)‖ ≤ ‖v point • G point‖
      simp only [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (symmetricTruncation_abs_le_self _ _ (by positivity))
        (symmetricTruncationDerivative_norm_le _ _ _) (norm_nonneg _) (abs_nonneg _)
  · filter_upwards with point
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [symmetricTruncation_eventually_eq (u point),
      symmetricTruncation_eventually_eq (v point)] with index hu hv
    change symmetricTruncation (index : ℝ) (u point) * symmetricTruncation (index : ℝ) (v point) = _
    rw [hu, hv]
  · filter_upwards with point
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [symmetricTruncation_eventually_eq (u point),
      symmetricTruncation_eventually_eq (v point),
      symmetricTruncationDerivative_eventually_eq (u point) (G point),
      symmetricTruncationDerivative_eventually_eq (v point) (H point)] with index hu hv hG hH
    change symmetricTruncation (index : ℝ) (u point) •
        symmetricTruncationDerivative (index : ℝ) (v point) (H point) +
      symmetricTruncation (index : ℝ) (v point) •
        symmetricTruncationDerivative (index : ℝ) (u point) (G point) = _
    simp only [Pi.add_apply]
    rw [hu, hv, hG, hH]

/-- L6 factors with L2 weak derivatives have a product in L3 and a genuine
weak derivative in L(3/2). All integrability is established before the
weak integral identity is passed through truncation. -/
theorem weak_mul_L6_L2 [IsFiniteMeasure (μ.restrict Ω)]
    {u v : E → ℝ} {G H : E → E →L[ℝ] ℝ}
    (hu : EllipticPdes.HasWeakFDerivOn Ω u G μ)
    (hv : EllipticPdes.HasWeakFDerivOn Ω v H μ)
    (hu6 : MemLp u 6 (μ.restrict Ω)) (hv6 : MemLp v 6 (μ.restrict Ω))
    (hG2 : MemLp G 2 (μ.restrict Ω)) (hH2 : MemLp H 2 (μ.restrict Ω)) :
    EllipticPdes.HasWeakFDerivOn Ω (fun point => u point * v point)
        (fun point => u point • H point + v point • G point) μ ∧
      MemLp (fun point => u point * v point) 3 (μ.restrict Ω) ∧
      MemLp (fun point => u point • H point + v point • G point) (3 / 2) (μ.restrict Ω) ∧
      eLpNorm (fun point => u point * v point) 3 (μ.restrict Ω) ≤
        eLpNorm u 6 (μ.restrict Ω) * eLpNorm v 6 (μ.restrict Ω) ∧
      eLpNorm (fun point => u point • H point + v point • G point) (3 / 2) (μ.restrict Ω) ≤
        eLpNorm u 6 (μ.restrict Ω) * eLpNorm H 2 (μ.restrict Ω) +
          eLpNorm v 6 (μ.restrict Ω) * eLpNorm G 2 (μ.restrict Ω) := by
  have hexponent : ENNReal.ofReal (3 / 2 : ℝ) = 3 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hthreeHalves : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [← hexponent, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  let : ENNReal.HolderTriple 6 6 3 := by
    have hreal : Real.HolderTriple 6 6 3 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat] using hreal.ennrealOfReal
  let : ENNReal.HolderTriple 6 2 (3 / 2) := by
    have hreal : Real.HolderTriple 6 2 (3 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat, hexponent] using hreal.ennrealOfReal
  have huv : MemLp (fun point => u point * v point) 3 (μ.restrict Ω) := hu6.fun_mul hv6
  have huH : MemLp (fun point => u point • H point) (3 / 2) (μ.restrict Ω) := hu6.smul hH2
  have hvG : MemLp (fun point => v point • G point) (3 / 2) (μ.restrict Ω) := hv6.smul hG2
  refine ⟨weak_mul_of_integrable_products hu hv (huv.integrable (by norm_num))
      (huH.integrable hthreeHalves) (hvG.integrable hthreeHalves),
    huv, huH.add hvG, ?_, ?_⟩
  · have hproduct : (u • v) = (fun point => u point * v point) := by
      funext point
      exact smul_eq_mul (u point) (v point)
    have hnorm := eLpNorm_smul_le_mul_eLpNorm (p := (6 : ℝ≥0∞)) (q := (6 : ℝ≥0∞))
      (r := (3 : ℝ≥0∞))
      hu6.aestronglyMeasurable hv6.aestronglyMeasurable
    rw [hproduct] at hnorm
    exact hnorm
  · exact (eLpNorm_add_le hthreeHalves).trans
      (add_le_add
        (eLpNorm_smul_le_mul_eLpNorm (p := (6 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
          (r := (3 / 2 : ℝ≥0∞)) hu6.aestronglyMeasurable hH2.aestronglyMeasurable)
        (eLpNorm_smul_le_mul_eLpNorm (p := (6 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
          (r := (3 / 2 : ℝ≥0∞)) hv6.aestronglyMeasurable hG2.aestronglyMeasurable))

end JSPPenrose.WeakRegularizedSource
