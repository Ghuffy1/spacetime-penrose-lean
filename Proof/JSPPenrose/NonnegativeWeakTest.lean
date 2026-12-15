module

public import EllipticPdes.Sobolev.GraphLattice
public import EllipticPdes.Regularity.MollifyWkInfty
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Nonnegative smooth approximations of bounded compactly supported W12 tests. -/

@[expose] public section

namespace JSPPenrose

noncomputable section
local instance phaseCoercionNonnegativeWeakTest {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} : CoeFun (EllipticPdes.testFunctions Ω) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨fun t => t.val⟩

open Filter MeasureTheory Metric Set
open scoped Topology Convolution RealInnerProductSpace ENNReal
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {dimension : ℕ}

theorem exists_nonnegative_bounded_smooth_weak_test_approximation
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : IsOpen region)
    {value : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {derivative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
    (hweak : HasWeakFDerivOn ⊤ value (fun point => innerSL ℝ (derivative point)) volume)
    (hvalue : MemLp value 2 volume) (hderivative : MemLp derivative 2 volume)
    (hcompact : HasCompactSupport value) (hsupport : tsupport value ⊆ region)
    (hmeasurable : Measurable value) (bound : ℝ)
    (hbound : ∀ᵐ point ∂volume, |value point| ≤ bound)
    (hnonnegative : ∀ᵐ point ∂volume, 0 ≤ value point) :
    ∃ sequence : ℕ → testFunctions region,
      (∀ index point, 0 ≤ sequence index point) ∧
      (∀ index point, |sequence index point| ≤ bound) ∧
      Tendsto (fun index => H1Graph.testGraphₗ volume region (sequence index)) atTop
        (𝓝 (H1Graph.mk
          ((hvalue.mono_measure Measure.restrict_le_self).toLp value)
          ((hderivative.mono_measure Measure.restrict_le_self).toLp derivative))) ∧
      ∀ᵐ point ∂volume, Tendsto (fun index => sequence index point) atTop (𝓝 (value point)) := by
  obtain ⟨radius, hradius, hthickening⟩ :=
    IsCompact.exists_cthickening_subset_open hcompact hregion hsupport
  let kernel : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin dimension)) := mollifier hradius
  let approximation := fun index =>
    (kernel index).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] value
  have hintegrable := H1Graph.integrable_of_memLp_hasCompactSupport hvalue hcompact
  have htest (index) : approximation index ∈ testFunctions region :=
    H1Graph.convolution_normed_mem_testFunctions hintegrable hcompact (kernel index)
      ((cthickening_mono (rOut_mollifier_le hradius index) _).trans hthickening)
  have happroximationBound (index point) : |approximation index point| ≤ bound := by
    dsimp only [approximation]
    rw [EllipticPdes.Embedding.convolution_lsmul_comm]
    exact
      abs_convolution_le_of_measurable (kernel index).nonneg_normed
        (kernel index).continuous_normed (kernel index).hasCompactSupport_normed
        (kernel index).integral_normed hmeasurable hbound point
  have happroximationNonnegative (index point) : 0 ≤ approximation index point := by
    change 0 ≤ ∫ other, (kernel index).normed volume other • value (point - other)
    apply integral_nonneg_of_ae
    have htranslate : MeasurePreserving (fun other : EuclideanSpace ℝ (Fin dimension) => point - other)
        volume volume := volume.measurePreserving_sub_left point
    filter_upwards [htranslate.quasiMeasurePreserving.ae hnonnegative] with other hother
    exact mul_nonneg ((kernel index).nonneg_normed other) hother
  let weakDerivative := fun point => innerSL ℝ (derivative point)
  have hweakDerivative : MemLp weakDerivative 2 volume :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin dimension) →L[ℝ]
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ).comp_memLp' hderivative
  have hfderiv (index point) : fderiv ℝ (approximation index) point =
      ((kernel index).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] weakDerivative) point := by
    have h := hasFDerivAt_convolution_of_forall_integral_eq (K := univ)
      (u := value) (G := weakDerivative)
      (by simpa using hintegrable.locallyIntegrable)
      (by simpa using hweakDerivative.locallyIntegrable one_le_two)
      (fun direction test htest htestCompact htestSupport =>
        (hweak direction).integral_eq htest htestCompact htestSupport)
      (kernel index) (y := point) (subset_univ _)
    simpa only [indicator_univ] using h.fderiv
  have hvalueConverges := tendsto_eLpNorm_normed_convolution_sub
    one_le_two ENNReal.ofNat_ne_top hvalue (tendsto_rOut_mollifier hradius)
  have hderivativeConverges := tendsto_eLpNorm_normed_convolution_sub
    one_le_two ENNReal.ofNat_ne_top hweakDerivative (tendsto_rOut_mollifier hradius)
  have hgraphConverges : Tendsto
      (fun index => H1Graph.testGraphₗ volume region ⟨approximation index, htest index⟩)
      atTop (𝓝 (H1Graph.mk
        ((hvalue.mono_measure Measure.restrict_le_self).toLp value)
        ((hderivative.mono_measure Measure.restrict_le_self).toLp derivative))) := by
    refine H1Graph.tendsto_mk_of_tendsto_eLpNorm
      (f := approximation) (g := fun index => gradient (approximation index)) _ _
      (fun index => H1Graph.coeFn_fnL_testGraphₗ ⟨_, htest index⟩)
      (fun index => H1Graph.coeFn_gradL_testGraphₗ ⟨_, htest index⟩) ?_ ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hvalueConverges (fun _ => zero_le) (fun index => ?_)
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hderivativeConverges (fun _ => zero_le) (fun index => ?_)
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_mono_ae
          (((continuous_gradient_of_mem (htest index)).aestronglyMeasurable).sub
            hderivative.aestronglyMeasurable) (Eventually.of_forall fun point => le_of_eq ?_))
      simp only [Pi.sub_apply, gradient, hfderiv]
      have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm
          (innerSL ℝ (derivative point)) = derivative point :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm_apply_apply _
      conv_lhs => rw [← hdual]
      rw [← map_sub, LinearIsometryEquiv.norm_map]
  obtain ⟨indices, hindices, halmostEverywhere⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      hvalueConverges).exists_seq_tendsto_ae
  refine ⟨fun index => ⟨approximation (indices index), htest (indices index)⟩,
    fun index point => happroximationNonnegative (indices index) point,
    fun index point => happroximationBound (indices index) point,
    hgraphConverges.comp hindices.tendsto_atTop, ?_⟩
  exact halmostEverywhere

theorem flux_inequality_of_nonnegative_bounded_weak_test
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : IsOpen region)
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hequation : ∀ test : testFunctions region, (∀ point, 0 ≤ test point) →
      0 ≤ ∫ point in region, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point))
    {value : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {derivative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
    (hweak : HasWeakFDerivOn ⊤ value (fun point => innerSL ℝ (derivative point)) volume)
    (hvalue : MemLp value 2 volume) (hderivative : MemLp derivative 2 volume)
    (hcompact : HasCompactSupport value) (hsupport : tsupport value ⊆ region)
    (hmeasurable : Measurable value) (bound : ℝ)
    (hbound : ∀ᵐ point ∂volume, |value point| ≤ bound)
    (hnonnegative : ∀ᵐ point ∂volume, 0 ≤ value point) :
    0 ≤ ∫ point in region, inner ℝ (flux point) (derivative point) := by
  obtain ⟨sequence, hsequenceNonnegative, _hsequenceBound, hgraphConverges, _hpointwise⟩ :=
    exists_nonnegative_bounded_smooth_weak_test_approximation hregion hweak hvalue hderivative
      hcompact hsupport hmeasurable bound hbound hnonnegative
  have hgradientConverges : Tendsto
      (fun index => H1Graph.gradL (H1Graph.testGraphₗ volume region (sequence index)))
      atTop (𝓝 ((hderivative.mono_measure Measure.restrict_le_self).toLp derivative)) :=
    (H1Graph.gradL (μ := volume) (Ω := region)).continuous.continuousAt.tendsto.comp hgraphConverges
  have hpairingConverges : Tendsto
      (fun index => inner ℝ flux (H1Graph.gradL (H1Graph.testGraphₗ volume region (sequence index))))
      atTop (𝓝 (inner ℝ flux ((hderivative.mono_measure Measure.restrict_le_self).toLp derivative))) :=
    (tendsto_const_nhds (x := flux)).inner hgradientConverges
  have hsequenceIntegral (index) :
      inner ℝ flux (H1Graph.gradL (H1Graph.testGraphₗ volume region (sequence index))) =
        ∫ point in region, inner ℝ (flux point)
          (gradient (sequence index : EuclideanSpace ℝ (Fin dimension) → ℝ) point) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H1Graph.coeFn_gradL_testGraphₗ (sequence index)] with point hpoint
    rw [hpoint]
  have hlimitIntegral : inner ℝ flux
      ((hderivative.mono_measure Measure.restrict_le_self).toLp derivative) =
        ∫ point in region, inner ℝ (flux point) (derivative point) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hderivative.mono_measure Measure.restrict_le_self).coeFn_toLp]
      with point hpoint
    rw [hpoint]
  rw [← hlimitIntegral]
  apply ge_of_tendsto' hpairingConverges
  intro index
  rw [hsequenceIntegral]
  exact hequation (sequence index) (hsequenceNonnegative index)

end

end JSPPenrose
