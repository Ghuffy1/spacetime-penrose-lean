module

public import JSPPenrose.WeakSobolevProduct
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
The mixed weak product rule used at the second step of the scalar
bootstrap. A bounded W(1,6) factor times an H1 and L6 factor has an L2
weak derivative on a finite-measure region.

The compact-range C2 chain rule then supplies L2 weak derivatives of
every component of the composed gradient. The positive square-root
specialization retains the actual first and second derivative formulas.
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

theorem memLp_eval_clm {G : E → E →L[ℝ] ℝ} {p : ℝ≥0∞}
    (hG : MemLp G p (μ.restrict Ω)) (direction : E) :
    MemLp (fun point => G point direction) p (μ.restrict Ω) := by
  refine hG.of_le_mul (c := ‖direction‖)
    (hG.aestronglyMeasurable.apply_continuousLinearMap direction) ?_
  filter_upwards with point
  exact ((G point).le_opNorm direction).trans_eq (mul_comm _ _)

/-- Finite measure converts the L3 term in the derivative to L2. -/
theorem weak_mul_bounded_W16_H1_L6 [IsFiniteMeasure (μ.restrict Ω)]
    {u v : E → ℝ} {G H : E → E →L[ℝ] ℝ}
    (hu : EllipticPdes.HasWeakFDerivOn Ω u G μ)
    (hv : EllipticPdes.HasWeakFDerivOn Ω v H μ)
    (huTop : MemLp u ∞ (μ.restrict Ω)) (hG6 : MemLp G 6 (μ.restrict Ω))
    (hv6 : MemLp v 6 (μ.restrict Ω)) (hH2 : MemLp H 2 (μ.restrict Ω)) :
    EllipticPdes.HasWeakFDerivOn Ω (fun point => u point * v point)
        (fun point => u point • H point + v point • G point) μ ∧
      MemLp (fun point => u point * v point) 2 (μ.restrict Ω) ∧
      MemLp (fun point => u point • H point + v point • G point) 2 (μ.restrict Ω) := by
  let : ENNReal.HolderTriple 6 6 3 := by
    have hreal : Real.HolderTriple 6 6 3 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat] using hreal.ennrealOfReal
  have huv : MemLp (fun point => u point * v point) 2 (μ.restrict Ω) :=
    huTop.fun_mul (hv6.mono_exponent (p := (2 : ℝ≥0∞)) (by norm_num))
  have huH : MemLp (fun point => u point • H point) 2 (μ.restrict Ω) := huTop.smul hH2
  have hvG : MemLp (fun point => v point • G point) 2 (μ.restrict Ω) :=
    (hv6.smul hG6 : MemLp (fun point => v point • G point) 3 (μ.restrict Ω)).mono_exponent (by norm_num)
  exact ⟨weak_mul_of_integrable_products hu hv (huv.integrable (by norm_num))
    (huH.integrable (by norm_num)) (hvG.integrable (by norm_num)), huv, huH.add hvG⟩

theorem memLp_top_of_weak_compact_range
    {u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hu : EllipticPdes.HasWeakFDerivOn Ω u G μ)
    {compact : Set ℝ} (hcompact : IsCompact compact)
    (hvalues : ∀ᵐ point ∂μ.restrict Ω, u point ∈ compact) :
    MemLp u ∞ (μ.restrict Ω) := by
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn
    (continuousOn_id : ContinuousOn (fun value : ℝ => value) compact)
  exact memLp_top_of_bound (hu 0).locallyIntegrableOn_fun.aestronglyMeasurable bound
    (hvalues.mono fun point hp => hbound (u point) hp)

theorem memLp_smul_top_left
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {weight : E → ℝ} {value : E → F} {p : ℝ≥0∞}
    (hweight : MemLp weight ∞ (μ.restrict Ω)) (hvalue : MemLp value p (μ.restrict Ω)) :
    MemLp (fun point => weight point • value point) p (μ.restrict Ω) := hweight.smul hvalue

/-- Composition with a C2 scalar map preserves H2 when the first derivative
is in L6. The second derivative formula is stated for each direction. -/
theorem compact_C2_weak_chain [IsFiniteMeasure (μ.restrict Ω)]
    {q : E → ℝ} {Q : E → E →L[ℝ] ℝ}
    (hq : EllipticPdes.HasWeakFDerivOn Ω q Q μ)
    (hQ6 : MemLp Q 6 (μ.restrict Ω))
    (second : E → E → E →L[ℝ] ℝ)
    (hsecond : ∀ direction, EllipticPdes.HasWeakFDerivOn Ω
      (fun point => Q point direction) (second direction) μ)
    (hsecondL2 : ∀ direction, MemLp (second direction) 2 (μ.restrict Ω))
    {compact domain : Set ℝ} (hcompact : IsCompact compact)
    (hdomain : IsOpen domain) (hsubset : compact ⊆ domain)
    (hvalues : ∀ᵐ point ∂μ.restrict Ω, q point ∈ compact)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f domain) :
    EllipticPdes.HasWeakFDerivOn Ω (fun point => f (q point))
        (fun point => deriv f (q point) • Q point) μ ∧
      MemLp (fun point => f (q point)) 2 (μ.restrict Ω) ∧
      MemLp (fun point => deriv f (q point) • Q point) 6 (μ.restrict Ω) ∧
      ∀ direction, EllipticPdes.HasWeakFDerivOn Ω
          (fun point => deriv f (q point) * Q point direction)
          (fun point => deriv f (q point) • second direction point +
            Q point direction • (deriv (deriv f) (q point) • Q point)) μ ∧
        MemLp (fun point => deriv f (q point) • second direction point +
          Q point direction • (deriv (deriv f) (q point) • Q point)) 2 (μ.restrict Ω) := by
  have hfOne : ContDiffOn ℝ 1 f domain := hf.of_le (by norm_num)
  have hfDerivative : ContDiffOn ℝ 1 (deriv f) domain :=
    hf.deriv_of_isOpen hdomain (by norm_num)
  have hcomposed := compact_chain_rule hcompact hdomain hsubset hfOne hq hvalues
  have hderivativeComposed := compact_chain_rule hcompact hdomain hsubset hfDerivative hq hvalues
  have hfTop : MemLp (fun point => f (q point)) ∞ (μ.restrict Ω) :=
    memLp_top_of_weak_compact_range hcomposed
      (hcompact.image_of_continuousOn (hfOne.continuousOn.mono hsubset))
      (hvalues.mono fun point hp => mem_image_of_mem f hp)
  have hfDerivativeTop : MemLp (fun point => deriv f (q point)) ∞ (μ.restrict Ω) :=
    memLp_top_of_weak_compact_range hderivativeComposed
      (hcompact.image_of_continuousOn (hfDerivative.continuousOn.mono hsubset))
      (hvalues.mono fun point hp => mem_image_of_mem (deriv f) hp)
  have hcomposedDerivative6 : MemLp (fun point => deriv (deriv f) (q point) • Q point)
      6 (μ.restrict Ω) := by
    obtain ⟨bound, hbound⟩ := exists_compact_chain_rule_bound (E := E) (μ := μ) (Ω := Ω)
      hcompact hdomain hsubset hfDerivative
    exact ((hbound q Q hq hvalues).2 6 hQ6).1
  refine ⟨hcomposed, hfTop.mono_exponent (by simp),
    memLp_smul_top_left hfDerivativeTop hQ6, fun direction => ?_⟩
  obtain ⟨hweak, -, hmem⟩ := weak_mul_bounded_W16_H1_L6 hderivativeComposed (hsecond direction)
    hfDerivativeTop hcomposedDerivative6 (memLp_eval_clm hQ6 direction) (hsecondL2 direction)
  exact ⟨hweak, hmem⟩

def sqrtFirstDerivative (value : ℝ) : ℝ := 1 / (2 * Real.sqrt value)

def sqrtSecondDerivative (value : ℝ) : ℝ := -(1 / (4 * Real.sqrt value ^ 3))

theorem sqrt_second_derivative (value : ℝ) (hvalue : 0 < value) :
    deriv (deriv Real.sqrt) value = sqrtSecondDerivative value := by
  have hne : Real.sqrt value ≠ 0 := (Real.sqrt_pos.mpr hvalue).ne'
  have hfirst : deriv Real.sqrt =ᶠ[𝓝 value] sqrtFirstDerivative := by
    filter_upwards [lt_mem_nhds hvalue] with other hother
    exact (Real.hasDerivAt_sqrt hother.ne').deriv
  have hderivative := ((Real.hasDerivAt_sqrt hvalue.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hne)
  have hderivativeAt : HasDerivAt sqrtFirstDerivative
      (-(2 * (1 / (2 * Real.sqrt value))) /
        (2 * Real.sqrt value) ^ 2) value := by
    have hinverse : (fun other : ℝ => 2 * Real.sqrt other)⁻¹ = sqrtFirstDerivative := by
      funext other
      simp only [Pi.inv_apply, sqrtFirstDerivative, one_div]
    rw [hinverse] at hderivative
    simpa only [one_div] using hderivative
  have hcoefficient :
      -(2 * (1 / (2 * Real.sqrt value))) /
          (2 * Real.sqrt value) ^ 2 = sqrtSecondDerivative value := by
    dsimp only [sqrtSecondDerivative]
    field_simp [hne]
    <;> ring
  exact hfirst.deriv_eq.trans (hderivativeAt.deriv.trans hcoefficient)

/-- Positive compact-range square root preserves the actual second weak
derivative data. The bound can depend on the positive lower endpoint. -/
theorem positive_sqrt_weak_H2 [IsFiniteMeasure (μ.restrict Ω)]
    {q : E → ℝ} {Q : E → E →L[ℝ] ℝ}
    (hq : EllipticPdes.HasWeakFDerivOn Ω q Q μ)
    (hQ6 : MemLp Q 6 (μ.restrict Ω))
    (second : E → E → E →L[ℝ] ℝ)
    (hsecond : ∀ direction, EllipticPdes.HasWeakFDerivOn Ω
      (fun point => Q point direction) (second direction) μ)
    (hsecondL2 : ∀ direction, MemLp (second direction) 2 (μ.restrict Ω))
    {lower upper : ℝ} (hlower : 0 < lower)
    (hvalues : ∀ᵐ point ∂μ.restrict Ω, q point ∈ Icc lower upper) :
    EllipticPdes.HasWeakFDerivOn Ω (fun point => Real.sqrt (q point))
        (fun point => sqrtFirstDerivative (q point) • Q point) μ ∧
      MemLp (fun point => Real.sqrt (q point)) 2 (μ.restrict Ω) ∧
      MemLp (fun point => sqrtFirstDerivative (q point) • Q point) 6 (μ.restrict Ω) ∧
      ∀ direction, EllipticPdes.HasWeakFDerivOn Ω
          (fun point => sqrtFirstDerivative (q point) * Q point direction)
          (fun point => sqrtFirstDerivative (q point) • second direction point +
            Q point direction • (sqrtSecondDerivative (q point) • Q point)) μ ∧
        MemLp (fun point => sqrtFirstDerivative (q point) • second direction point +
          Q point direction • (sqrtSecondDerivative (q point) • Q point)) 2 (μ.restrict Ω) := by
  have hsmooth : ContDiffOn ℝ 2 Real.sqrt (Ioi 0) :=
    fun point hp => (Real.contDiffAt_sqrt hp.ne').contDiffWithinAt
  obtain ⟨hchain, hvalue, hfirst, hsecondChain⟩ := compact_C2_weak_chain hq hQ6 second hsecond hsecondL2
    isCompact_Icc isOpen_Ioi (fun point hp => hlower.trans_le hp.1) hvalues Real.sqrt hsmooth
  have hfirstEqual : (fun point => deriv Real.sqrt (q point)) =ᵐ[μ.restrict Ω]
      (fun point => sqrtFirstDerivative (q point)) := by
    filter_upwards [hvalues] with point hp
    exact (Real.hasDerivAt_sqrt (hlower.trans_le hp.1).ne').deriv
  have hsecondEqual : (fun point => deriv (deriv Real.sqrt) (q point)) =ᵐ[μ.restrict Ω]
      (fun point => sqrtSecondDerivative (q point)) := by
    filter_upwards [hvalues] with point hp
    exact sqrt_second_derivative (q point) (hlower.trans_le hp.1)
  have hfirstFieldEqual : (fun point => deriv Real.sqrt (q point) • Q point)
      =ᵐ[μ.restrict Ω] (fun point => sqrtFirstDerivative (q point) • Q point) := by
    filter_upwards [hfirstEqual] with point hp
    rw [hp]
  refine ⟨hchain.congr_ae EventuallyEq.rfl hfirstFieldEqual, hvalue,
    hfirst.ae_eq hfirstFieldEqual, fun direction => ?_⟩
  have hfunctionEqual : (fun point => deriv Real.sqrt (q point) * Q point direction)
      =ᵐ[μ.restrict Ω] (fun point => sqrtFirstDerivative (q point) * Q point direction) := by
    filter_upwards [hfirstEqual] with point hp
    rw [hp]
  have hfieldEqual :
      (fun point => deriv Real.sqrt (q point) • second direction point +
        Q point direction • (deriv (deriv Real.sqrt) (q point) • Q point)) =ᵐ[μ.restrict Ω]
      (fun point => sqrtFirstDerivative (q point) • second direction point +
        Q point direction • (sqrtSecondDerivative (q point) • Q point)) := by
    filter_upwards [hfirstEqual, hsecondEqual] with point hf hs
    rw [hf, hs]
  exact ⟨((hsecondChain direction).1).congr_ae hfunctionEqual hfieldEqual,
    ((hsecondChain direction).2).ae_eq hfieldEqual⟩

end JSPPenrose.WeakRegularizedSource
