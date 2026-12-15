module

public import EllipticPdes.Embedding.WeakDerivChain
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
The nonlinear source has genuine weak first derivatives when its vector
argument has bounded values and an L2 weak derivative. The argument uses
scalar compact-range chain rules and weak product rules. Classical second
differentiability of an underlying scalar solution is absent from the
hypotheses.

The positive lower bound for the radicand can depend on the fixed nonzero
regularization parameter. This module establishes H1 regularity of the
source. Higher Sobolev bootstrap and boundary regularity require further
arguments.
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

/-- A scalar C1 map near a compact set admits a global C1 extension whose
derivative is bounded and which agrees with the original map near that set. -/
theorem exists_bounded_deriv_extension
    {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ∃ extension : ℝ → ℝ, ContDiff ℝ 1 extension ∧
      (∀ point ∈ K, extension =ᶠ[𝓝 point] f) ∧
      ∃ bound : ℝ≥0, ∀ point, ‖deriv extension point‖₊ ≤ bound := by
  obtain ⟨L, hLcompact, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨cutoff, hcutoff, hsupport, hsupportU, hone, -⟩ :=
    EllipticPdes.exists_contDiff_one_on_compact hLcompact hU hLU
  let extension : ℝ → ℝ := fun point => cutoff point * f point
  have hcutoffC1 : ContDiff ℝ 1 cutoff := hcutoff.of_le (by simp)
  have hextension : ContDiff ℝ 1 extension := by
    rw [contDiff_iff_contDiffAt]
    intro point
    by_cases hpoint : point ∈ tsupport cutoff
    · exact hcutoffC1.contDiffAt.mul
        (hf.contDiffAt (hU.mem_nhds (hsupportU hpoint)))
    · have hzero : cutoff =ᶠ[𝓝 point] (0 : ℝ → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hpoint
      have hconstant : ContDiffAt ℝ 1 (fun _ : ℝ => (0 : ℝ)) point := contDiffAt_const
      apply hconstant.congr_of_eventuallyEq
      filter_upwards [hzero] with other hother
      simp only [extension, hother, Pi.zero_apply, zero_mul]
  have hequal (point : ℝ) (hpoint : point ∈ K) : extension =ᶠ[𝓝 point] f := by
    filter_upwards [isOpen_interior.mem_nhds (hKL hpoint)] with other hother
    simp only [extension, hone other (interior_subset hother), one_mul]
  have hextensionSupport : HasCompactSupport extension := hsupport.mul_right
  obtain ⟨bound, hbound⟩ := hextensionSupport.deriv.exists_bound_of_continuous
    hextension.continuous_deriv_one
  refine ⟨extension, hextension, hequal, Real.toNNReal bound, fun point => ?_⟩
  exact_mod_cast (hbound point).trans (Real.le_coe_toNNReal bound)

/-- Compact-range chain rule, with a derivative norm constant selected
before the weakly differentiable inner function. -/
theorem exists_compact_chain_rule_bound
    {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ∃ bound : ℝ≥0, ∀ (u : E → ℝ) (G : E → E →L[ℝ] ℝ),
      EllipticPdes.HasWeakFDerivOn Ω u G μ →
      (∀ᵐ point ∂μ.restrict Ω, u point ∈ K) →
      EllipticPdes.HasWeakFDerivOn Ω (fun point => f (u point))
        (fun point => deriv f (u point) • G point) μ ∧
      (∀ p : ℝ≥0∞, MemLp G p (μ.restrict Ω) →
        MemLp (fun point => deriv f (u point) • G point) p (μ.restrict Ω) ∧
          eLpNorm (fun point => deriv f (u point) • G point) p (μ.restrict Ω) ≤
            (bound : ℝ≥0∞) * eLpNorm G p (μ.restrict Ω)) := by
  obtain ⟨extension, hextension, hequal, bound, hbound⟩ :=
    exists_bounded_deriv_extension hK hU hKU hf
  refine ⟨bound, fun u G hweak hvalues => ?_⟩
  have hcomposed := hweak.comp_contDiff hextension hbound
  have hfunction : (fun point => extension (u point)) =ᵐ[μ.restrict Ω]
      (fun point => f (u point)) := by
    filter_upwards [hvalues] with point hpoint
    exact (hequal (u point) hpoint).self_of_nhds
  have hderivative : (fun point => deriv extension (u point) • G point)
      =ᵐ[μ.restrict Ω] (fun point => deriv f (u point) • G point) := by
    filter_upwards [hvalues] with point hpoint
    rw [(hequal (u point) hpoint).deriv_eq]
  refine ⟨hcomposed.congr_ae hfunction hderivative, fun p hG => ?_⟩
  have hum : AEStronglyMeasurable u (μ.restrict Ω) :=
    (hweak 0).locallyIntegrableOn_fun.aestronglyMeasurable
  have hmeasurable : AEStronglyMeasurable
      (fun point => deriv extension (u point) • G point) (μ.restrict Ω) :=
    (hextension.continuous_deriv_one.comp_aestronglyMeasurable hum).smul
      hG.aestronglyMeasurable
  have hnorm : ∀ᵐ point ∂μ.restrict Ω,
      ‖deriv extension (u point) • G point‖ ≤ (bound : ℝ) * ‖G point‖ := by
    filter_upwards with point
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbound (u point)) (norm_nonneg _)
  have hmem := hG.of_le_mul (c := (bound : ℝ)) hmeasurable hnorm
  refine ⟨hmem.ae_eq hderivative, ?_⟩
  rw [← eLpNorm_congr_ae hderivative]
  simpa only [ENNReal.ofReal_coe_nnreal] using
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeasurable hnorm p

theorem compact_chain_rule
    {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hweak : EllipticPdes.HasWeakFDerivOn Ω u G μ)
    (hvalues : ∀ᵐ point ∂μ.restrict Ω, u point ∈ K) :
    EllipticPdes.HasWeakFDerivOn Ω (fun point => f (u point))
      (fun point => deriv f (u point) • G point) μ := by
  obtain ⟨bound, hbound⟩ := exists_compact_chain_rule_bound (E := E) (μ := μ)
    (Ω := Ω) hK hU hKU hf
  exact (hbound u G hweak hvalues).1

theorem weak_square_of_bounded
    {u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hweak : EllipticPdes.HasWeakFDerivOn Ω u G μ)
    {bound : ℝ} (hbound : ∀ᵐ point ∂μ.restrict Ω, |u point| ≤ bound) :
    EllipticPdes.HasWeakFDerivOn Ω (fun point => u point ^ 2)
      (fun point => (2 * u point) • G point) μ := by
  have hvalues : ∀ᵐ point ∂μ.restrict Ω, u point ∈ Icc (-bound) bound := by
    filter_upwards [hbound] with point hpoint
    exact abs_le.mp hpoint
  have hchain := compact_chain_rule isCompact_Icc isOpen_univ (subset_univ _)
    (f := fun value : ℝ => value ^ 2)
    ((contDiff_id.pow 2).contDiffOn : ContDiffOn ℝ 1 (fun value : ℝ => value ^ 2) univ)
    hweak hvalues
  simpa only [deriv_pow_field, Nat.cast_ofNat, Nat.reduceSub, pow_one] using hchain

/-- Leibniz rule for two bounded weakly differentiable scalar functions. -/
theorem weak_mul_of_bounded
    {u v : E → ℝ} {G H : E → E →L[ℝ] ℝ}
    (hu : EllipticPdes.HasWeakFDerivOn Ω u G μ)
    (hv : EllipticPdes.HasWeakFDerivOn Ω v H μ)
    {uBound vBound : ℝ}
    (huBound : ∀ᵐ point ∂μ.restrict Ω, |u point| ≤ uBound)
    (hvBound : ∀ᵐ point ∂μ.restrict Ω, |v point| ≤ vBound) :
    EllipticPdes.HasWeakFDerivOn Ω (fun point => u point * v point)
      (fun point => u point • H point + v point • G point) μ := by
  have hsumBound : ∀ᵐ point ∂μ.restrict Ω, |(u + v) point| ≤ uBound + vBound := by
    filter_upwards [huBound, hvBound] with point hup hvp
    change |u point + v point| ≤ uBound + vBound
    exact (abs_add_le (u point) (v point)).trans (add_le_add hup hvp)
  have hsum := weak_square_of_bounded (hu.add hv) hsumBound
  have huSquare := weak_square_of_bounded hu huBound
  have hvSquare := weak_square_of_bounded hv hvBound
  have hproduct := ((hsum.sub huSquare).sub hvSquare).const_smul (1 / 2 : ℝ)
  refine hproduct.congr_ae (Eventually.of_forall fun point => ?_)
    (Eventually.of_forall fun point => ?_)
  · simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  · ext direction
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      _root_.smul_apply, _root_.add_apply, _root_.sub_apply, smul_eq_mul]
    ring

theorem memLp_smul_of_bounded
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {weight : E → ℝ} {value : E → F} {p : ℝ≥0∞}
    (hweight : AEStronglyMeasurable weight (μ.restrict Ω))
    (hvalue : MemLp value p (μ.restrict Ω))
    {bound : ℝ} (hbound : ∀ᵐ point ∂μ.restrict Ω, |weight point| ≤ bound) :
    MemLp (fun point => weight point • value point) p (μ.restrict Ω) := by
  refine hvalue.of_le_mul (c := bound) (hweight.smul hvalue.aestronglyMeasurable) ?_
  filter_upwards [hbound] with point hpoint
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hpoint (norm_nonneg _)

theorem exists_weak_mul_memLp
    {u v : E → ℝ} {G H : E → E →L[ℝ] ℝ}
    (hu : EllipticPdes.HasWeakFDerivOn Ω u G μ)
    (hv : EllipticPdes.HasWeakFDerivOn Ω v H μ)
    {uBound vBound : ℝ}
    (huBound : ∀ᵐ point ∂μ.restrict Ω, |u point| ≤ uBound)
    (hvBound : ∀ᵐ point ∂μ.restrict Ω, |v point| ≤ vBound)
    {p : ℝ≥0∞} (hG : MemLp G p (μ.restrict Ω)) (hH : MemLp H p (μ.restrict Ω)) :
    ∃ productDerivative : E → E →L[ℝ] ℝ,
      EllipticPdes.HasWeakFDerivOn Ω (fun point => u point * v point) productDerivative μ ∧
        MemLp productDerivative p (μ.restrict Ω) := by
  refine ⟨fun point => u point • H point + v point • G point,
    weak_mul_of_bounded hu hv huBound hvBound, ?_⟩
  exact (memLp_smul_of_bounded (hu 0).locallyIntegrableOn_fun.aestronglyMeasurable hH huBound).add
    (memLp_smul_of_bounded (hv 0).locallyIntegrableOn_fun.aestronglyMeasurable hG hvBound)

/-- The scalar square root has a genuine Lp weak derivative on a compact
positive range. Its bound can depend on the positive lower endpoint. -/
theorem exists_weak_sqrt_memLp
    {u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hweak : EllipticPdes.HasWeakFDerivOn Ω u G μ)
    {lower upper : ℝ} (hlower : 0 < lower)
    (hvalues : ∀ᵐ point ∂μ.restrict Ω, u point ∈ Icc lower upper)
    {p : ℝ≥0∞} (hG : MemLp G p (μ.restrict Ω)) :
    EllipticPdes.HasWeakFDerivOn Ω (fun point => Real.sqrt (u point))
      (fun point => (1 / (2 * Real.sqrt (u point))) • G point) μ ∧
      MemLp (fun point => (1 / (2 * Real.sqrt (u point))) • G point) p (μ.restrict Ω) := by
  have hsqrt : ContDiffOn ℝ 1 Real.sqrt (Ioi 0) := by
    intro point hpoint
    exact (Real.contDiffAt_sqrt hpoint.ne').contDiffWithinAt
  obtain ⟨bound, hbound⟩ := exists_compact_chain_rule_bound (E := E) (μ := μ)
    (Ω := Ω) isCompact_Icc isOpen_Ioi
    (fun point hpoint => hlower.trans_le hpoint.1) hsqrt
  obtain ⟨hchain, hmem⟩ := hbound u G hweak hvalues
  have hderivative : (fun point => deriv Real.sqrt (u point) • G point)
      =ᵐ[μ.restrict Ω] (fun point => (1 / (2 * Real.sqrt (u point))) • G point) := by
    filter_upwards [hvalues] with point hpoint
    rw [(Real.hasDerivAt_sqrt (hlower.trans_le hpoint.1).ne').deriv]
  exact ⟨hchain.congr_ae Filter.EventuallyEq.rfl hderivative,
    ((hmem p hG).1).ae_eq hderivative⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1200000 in
/-- A finite-dimensional regularized quadratic source is H1 whenever its
bounded arguments have L2 weak derivatives and its radicand stays positive.
For a C1 scalar solution, the vector inputs are its first derivatives and
their weak derivative fields are supplied by local H2 regularity. -/
theorem exists_regularized_quadratic_source_weak_H1
    {ι : Type*} [Fintype ι] [IsFiniteMeasure (μ.restrict Ω)]
    (coefficient : ι → ι → E → ℝ) (vector : ι → E → ℝ)
    (regularizer weight forcing : E → ℝ)
    (coefficientDerivative : ι → ι → E → E →L[ℝ] ℝ)
    (vectorDerivative : ι → E → E →L[ℝ] ℝ)
    (regularizerDerivative weightDerivative forcingDerivative : E → E →L[ℝ] ℝ)
    (hcoefficient : ∀ first second, EllipticPdes.HasWeakFDerivOn Ω
      (coefficient first second) (coefficientDerivative first second) μ)
    (hvector : ∀ index, EllipticPdes.HasWeakFDerivOn Ω
      (vector index) (vectorDerivative index) μ)
    (hregularizer : EllipticPdes.HasWeakFDerivOn Ω regularizer regularizerDerivative μ)
    (hweight : EllipticPdes.HasWeakFDerivOn Ω weight weightDerivative μ)
    (hforcing : EllipticPdes.HasWeakFDerivOn Ω forcing forcingDerivative μ)
    (hcoefficientL2 : ∀ first second, MemLp (coefficientDerivative first second) 2 (μ.restrict Ω))
    (hvectorL2 : ∀ index, MemLp (vectorDerivative index) 2 (μ.restrict Ω))
    (hregularizerL2 : MemLp regularizerDerivative 2 (μ.restrict Ω))
    (hweightL2 : MemLp weightDerivative 2 (μ.restrict Ω))
    (hforcingL2 : MemLp forcingDerivative 2 (μ.restrict Ω))
    (bound lower : ℝ) (hbound : 0 ≤ bound) (hlower : 0 < lower)
    (hcoefficientBound : ∀ first second, ∀ᵐ point ∂μ.restrict Ω,
      |coefficient first second point| ≤ bound)
    (hvectorBound : ∀ index, ∀ᵐ point ∂μ.restrict Ω, |vector index point| ≤ bound)
    (hregularizerBound : ∀ᵐ point ∂μ.restrict Ω, |regularizer point| ≤ bound)
    (hweightBound : ∀ᵐ point ∂μ.restrict Ω, |weight point| ≤ bound)
    (hforcingBound : ∀ᵐ point ∂μ.restrict Ω, |forcing point| ≤ bound)
    (hpositive : ∀ᵐ point ∂μ.restrict Ω,
      lower ≤ (∑ first, ∑ second,
        coefficient first second point * vector first point * vector second point) +
          regularizer point ^ 2) :
    ∃ sourceDerivative : E → E →L[ℝ] ℝ,
      EllipticPdes.HasWeakFDerivOn Ω
        (fun point => weight point * Real.sqrt
          ((∑ first, ∑ second,
            coefficient first second point * vector first point * vector second point) +
              regularizer point ^ 2) + forcing point) sourceDerivative μ ∧
        MemLp (fun point => weight point * Real.sqrt
          ((∑ first, ∑ second,
            coefficient first second point * vector first point * vector second point) +
              regularizer point ^ 2) + forcing point) 2 (μ.restrict Ω) ∧
        MemLp sourceDerivative 2 (μ.restrict Ω) := by
  classical
  let term (first second : ι) (point : E) : ℝ :=
    coefficient first second point * vector first point * vector second point
  have hterm (first second : ι) : ∃ derivative : E → E →L[ℝ] ℝ,
      EllipticPdes.HasWeakFDerivOn Ω (term first second) derivative μ ∧
        MemLp derivative 2 (μ.restrict Ω) := by
    obtain ⟨firstDerivative, hfirstWeak, hfirstMem⟩ :
        ∃ firstDerivative : E → E →L[ℝ] ℝ,
          EllipticPdes.HasWeakFDerivOn Ω
            (fun point => coefficient first second point * vector first point) firstDerivative μ ∧
            MemLp firstDerivative 2 (μ.restrict Ω) := exists_weak_mul_memLp
      (hcoefficient first second) (hvector first)
      (hcoefficientBound first second) (hvectorBound first)
      (hcoefficientL2 first second) (hvectorL2 first)
    have hfirstBound : ∀ᵐ point ∂μ.restrict Ω,
        |coefficient first second point * vector first point| ≤ bound * bound := by
      filter_upwards [hcoefficientBound first second, hvectorBound first] with point hc hv
      rw [abs_mul]
      exact mul_le_mul hc hv (abs_nonneg _) hbound
    exact exists_weak_mul_memLp hfirstWeak (hvector second) hfirstBound (hvectorBound second)
      hfirstMem (hvectorL2 second)
  choose termDerivative htermWeak htermMem using hterm
  let radicand : E → ℝ := fun point => (∑ first, ∑ second, term first second point) +
    regularizer point ^ 2
  obtain ⟨regularizerSquareDerivative, hregularizerSquareWeak, hregularizerSquareMem⟩ :
      ∃ squareDerivative : E → E →L[ℝ] ℝ,
        EllipticPdes.HasWeakFDerivOn Ω (fun point => regularizer point * regularizer point)
          squareDerivative μ ∧ MemLp squareDerivative 2 (μ.restrict Ω) :=
    exists_weak_mul_memLp hregularizer hregularizer hregularizerBound hregularizerBound
      hregularizerL2 hregularizerL2
  let rowValue (first : ι) : E → ℝ := ∑ second, term first second
  let rowDerivative (first : ι) : E → E →L[ℝ] ℝ := ∑ second, termDerivative first second
  have hrowWeak (first : ι) : EllipticPdes.HasWeakFDerivOn Ω
      (rowValue first) (rowDerivative first) μ := by
    change EllipticPdes.HasWeakFDerivOn Ω (∑ second : ι, term first second)
      (∑ second : ι, termDerivative first second) μ
    exact EllipticPdes.HasWeakFDerivOn.sum (E := E) (F := ℝ) (Ω := Ω) (μ := μ)
      (u := term first) (G := termDerivative first) (Finset.univ : Finset ι)
      (fun second _ => htermWeak first second)
  have hrowMem (first : ι) : MemLp (rowDerivative first) 2 (μ.restrict Ω) := by
    change MemLp (∑ second : ι, termDerivative first second) 2 (μ.restrict Ω)
    exact memLp_finsetSum' (μ := μ.restrict Ω) (p := 2)
      (f := termDerivative first) (Finset.univ : Finset ι) (fun second _ => htermMem first second)
  let sumValue : E → ℝ := ∑ first, rowValue first
  let sumDerivative : E → E →L[ℝ] ℝ := ∑ first, rowDerivative first
  have hsumWeak : EllipticPdes.HasWeakFDerivOn Ω sumValue sumDerivative μ := by
    change EllipticPdes.HasWeakFDerivOn Ω (∑ first : ι, rowValue first)
      (∑ first : ι, rowDerivative first) μ
    exact EllipticPdes.HasWeakFDerivOn.sum (E := E) (F := ℝ) (Ω := Ω) (μ := μ)
      (u := rowValue) (G := rowDerivative) (Finset.univ : Finset ι) (fun first _ => hrowWeak first)
  have hsumMem : MemLp sumDerivative 2 (μ.restrict Ω) := by
    change MemLp (∑ first : ι, rowDerivative first) 2 (μ.restrict Ω)
    exact memLp_finsetSum' (μ := μ.restrict Ω) (p := 2)
      (f := rowDerivative) (Finset.univ : Finset ι) (fun first _ => hrowMem first)
  let radicandDerivative : E → E →L[ℝ] ℝ := sumDerivative + regularizerSquareDerivative
  have hradicandWeak : EllipticPdes.HasWeakFDerivOn Ω radicand radicandDerivative μ := by
    have hsum : EllipticPdes.HasWeakFDerivOn Ω
        (sumValue + fun point => regularizer point * regularizer point) radicandDerivative μ :=
      hsumWeak.add hregularizerSquareWeak
    apply hsum.congr_ae _ EventuallyEq.rfl
    exact Eventually.of_forall fun point => by
      simp only [sumValue, rowValue, radicand, Pi.add_apply, Finset.sum_apply, pow_two]
  have hradicandMem : MemLp radicandDerivative 2 (μ.restrict Ω) :=
    hsumMem.add hregularizerSquareMem
  let upper : ℝ := (∑ _first : ι, ∑ _second : ι, bound * bound * bound) + bound * bound
  have hvalues : ∀ᵐ point ∂μ.restrict Ω, radicand point ∈ Icc lower upper := by
    filter_upwards [ae_all_iff.2 (fun first => ae_all_iff.2 (hcoefficientBound first)),
      ae_all_iff.2 hvectorBound, hregularizerBound, hpositive]
      with point hc hv hr hp
    refine ⟨hp, le_trans (le_abs_self (radicand point)) ?_⟩
    calc
      |radicand point| ≤ (∑ first, ∑ second, |term first second point|) +
          |regularizer point| * |regularizer point| := by
        dsimp only [radicand]
        apply (abs_add_le _ _).trans
        apply add_le_add
        · exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun first _ => Finset.abs_sum_le_sum_abs _ _)
        · simp only [pow_two, abs_mul]
          exact le_rfl
      _ ≤ upper := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro first _
          apply Finset.sum_le_sum
          intro second _
          simp only [term, abs_mul]
          exact mul_le_mul (mul_le_mul (hc first second) (hv first) (abs_nonneg _) hbound)
            (hv second) (abs_nonneg _) (mul_nonneg hbound hbound)
        · exact mul_le_mul hr hr (abs_nonneg _) hbound
  let sqrtDerivative (point : E) : E →L[ℝ] ℝ :=
    (1 / (2 * Real.sqrt (radicand point))) • radicandDerivative point
  have hsqrtData :
      EllipticPdes.HasWeakFDerivOn Ω (fun point => Real.sqrt (radicand point)) sqrtDerivative μ ∧
        MemLp sqrtDerivative 2 (μ.restrict Ω) :=
    exists_weak_sqrt_memLp hradicandWeak hlower hvalues hradicandMem
  have hsqrtBound : ∀ᵐ point ∂μ.restrict Ω, |Real.sqrt (radicand point)| ≤ Real.sqrt upper := by
    filter_upwards [hvalues] with point hpoint
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hpoint.2
  obtain ⟨weightedDerivative, hweightedWeak, hweightedMem⟩ :
      ∃ weightedDerivative : E → E →L[ℝ] ℝ,
        EllipticPdes.HasWeakFDerivOn Ω
          (fun point => weight point * Real.sqrt (radicand point)) weightedDerivative μ ∧
          MemLp weightedDerivative 2 (μ.restrict Ω) :=
    exists_weak_mul_memLp hweight hsqrtData.1 hweightBound hsqrtBound hweightL2 hsqrtData.2
  let sourceValue (point : E) : ℝ := weight point * Real.sqrt (radicand point) + forcing point
  let sourceDerivative : E → E →L[ℝ] ℝ := weightedDerivative + forcingDerivative
  have hsourceWeak : EllipticPdes.HasWeakFDerivOn Ω sourceValue sourceDerivative μ := by
    apply (hweightedWeak.add hforcing).congr_ae _ EventuallyEq.rfl
    exact Eventually.of_forall fun point => Pi.add_apply _ _ point
  have hsourceMem : MemLp
      sourceValue 2 (μ.restrict Ω) := by
    apply MemLp.of_bound (hsourceWeak 0).locallyIntegrableOn_fun.aestronglyMeasurable
      (bound * Real.sqrt upper + bound)
    filter_upwards [hweightBound, hsqrtBound, hforcingBound] with point hw hs hf
    change |weight point * Real.sqrt (radicand point) + forcing point| ≤ _
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul hw hs (abs_nonneg _) hbound) hf)
  have hsourceDerivativeMem : MemLp sourceDerivative 2 (μ.restrict Ω) :=
    hweightedMem.add hforcingL2
  exact ⟨sourceDerivative, hsourceWeak, hsourceMem, hsourceDerivativeMem⟩

end JSPPenrose.WeakRegularizedSource
