module

public import JSPPenrose.NonnegativeWeakTest
public import EllipticPdes.Sobolev.GraphEuclidean

/-! The original smooth supersolution inequality extends to nonnegative H01 tests. -/

@[expose] public section

namespace JSPPenrose

noncomputable section
local instance phaseCoercionNonnegativeH01Test {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} : CoeFun (EllipticPdes.testFunctions Ω) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨fun t => t.val⟩

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open TopologicalSpace EllipticPdes

variable {dimension : ℕ}

theorem flux_inequality_of_nonnegative_H01_test
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : IsOpen region)
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hequation : ∀ test : testFunctions region, (∀ point, 0 ≤ test point) →
      0 ≤ ∫ point in region, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point))
    (test : H1Graph.H01 volume region)
    (hnonnegative : ∀ᵐ point ∂volume.restrict region, 0 ≤ H1Graph.fnL test.val point) :
    0 ≤ inner ℝ flux (H1Graph.gradL test.val) := by
  classical
  obtain ⟨sequence, hsequence⟩ := H1Graph.exists_seq_testGraphₗ_tendsto test.property
  obtain ⟨hvalues, hgradients⟩ := H1Graph.tendsto_iff.mp hsequence
  let value : EuclideanSpace ℝ (Fin dimension) → ℝ := H1Graph.fnL test.val
  let derivative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension) :=
    H1Graph.gradL test.val
  let approximant := fun index => (sequence index : EuclideanSpace ℝ (Fin dimension) → ℝ)
  have hvalueMem : MemLp value 2 (volume.restrict region) := Lp.memLp _
  have hderivativeMem : MemLp derivative 2 (volume.restrict region) := Lp.memLp _
  have hvaluesNorm : Tendsto
      (fun index => eLpNorm (approximant index - value) 2 (volume.restrict region))
      atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hvalues).congr fun index =>
      eLpNorm_congr_ae ((H1Graph.coeFn_fnL_testGraphₗ (sequence index)).sub EventuallyEq.rfl)
  have hgradientsNorm : Tendsto
      (fun index => eLpNorm (gradient (approximant index) - derivative) 2 (volume.restrict region))
      atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hgradients).congr fun index =>
      eLpNorm_congr_ae ((H1Graph.coeFn_gradL_testGraphₗ (sequence index)).sub EventuallyEq.rfl)
  obtain ⟨indices, hindices, hpointwise⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      hvaluesNorm).exists_seq_tendsto_ae
  have hlevel : ∀ᵐ point ∂volume.restrict region,
      value point = 0 → derivative point = 0 :=
    H1Graph.ae_gradL_eq_zero_of_fnL_eq hregion (H1Graph.H01_le_W12 test.property) 0
  let positiveValue := fun index point => max (approximant (indices index) point - 0) 0
  let positiveDerivative := fun index point =>
    if 0 < approximant (indices index) point then gradient (approximant (indices index)) point else 0
  have hpositiveValueMem (index) : MemLp (positiveValue index) 2 volume :=
    (((sequence (indices index)).property.1.continuous.sub continuous_const).max continuous_const).memLp_of_hasCompactSupport
      (H1Graph.hasCompactSupport_posPart_sub_const (sequence (indices index)).property
        (le_rfl : (0 : ℝ) ≤ 0)).1
  have hpositiveDerivativeMem (index) : MemLp (positiveDerivative index) 2 volume :=
    memLp_ite_lt_vec
      ((sequence (indices index)).property.1.continuous.memLp_of_hasCompactSupport
        (sequence (indices index)).property.2.1)
      ((continuous_gradient_of_mem (sequence (indices index)).property).memLp_of_hasCompactSupport
        (hasCompactSupport_gradient_of_mem (sequence (indices index)).property)) 0
  have hpositiveWeak (index) : HasWeakFDerivOn ⊤ (positiveValue index)
      (fun point => innerSL ℝ (positiveDerivative index point)) volume := by
    have h := ((hasWeakFDerivOn_fderiv (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin dimension))))
      (μ := volume) (u := approximant (indices index))
      ((sequence (indices index)).property.1.of_le (by exact_mod_cast le_top)).contDiffOn).sub_const 0).posPart
    refine h.congr_ae EventuallyEq.rfl (Eventually.of_forall fun point => ?_)
    simp only [positiveDerivative, sub_pos]
    split_ifs
    · exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).apply_symm_apply _).symm
    · simp
  have hpositivePairing (index) :
      0 ≤ inner ℝ flux
        (((hpositiveDerivativeMem index).mono_measure Measure.restrict_le_self).toLp
          (positiveDerivative index)) := by
    have hcompact := H1Graph.hasCompactSupport_posPart_sub_const
      (sequence (indices index)).property (le_rfl : (0 : ℝ) ≤ 0)
    have hcontinuous : Continuous (positiveValue index) :=
      ((sequence (indices index)).property.1.continuous.sub continuous_const).max continuous_const
    obtain ⟨bound, hbound⟩ := hcompact.1.exists_bound_of_continuous hcontinuous
    have htest := flux_inequality_of_nonnegative_bounded_weak_test hregion flux hequation
      (hpositiveWeak index) (hpositiveValueMem index) (hpositiveDerivativeMem index)
      hcompact.1 hcompact.2 hcontinuous.measurable bound
      (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hbound point)
      (Eventually.of_forall fun point => le_max_right _ _)
    have hequal : inner ℝ flux
        (((hpositiveDerivativeMem index).mono_measure Measure.restrict_le_self).toLp
          (positiveDerivative index)) =
        ∫ point in region, inner ℝ (flux point) (positiveDerivative index point) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [((hpositiveDerivativeMem index).mono_measure Measure.restrict_le_self).coeFn_toLp]
        with point hpoint
      rw [hpoint]
    exact hequal.symm ▸ htest
  have hlimitField : (fun point => if 0 < value point then derivative point else 0)
      =ᵐ[volume.restrict region] derivative := by
    filter_upwards [hnonnegative, hlevel] with point hnonnegativeAt hlevelAt
    by_cases hpositive : 0 < value point
    · simp only [hpositive, ↓reduceIte]
    · have hzero : value point = 0 := le_antisymm (le_of_not_gt hpositive) hnonnegativeAt
      simp only [hpositive, ↓reduceIte, hlevelAt hzero]
  have htruncatedConverges : Tendsto
      (fun index => eLpNorm (positiveDerivative index -
        fun point => if 0 < value point then derivative point else 0) 2 (volume.restrict region))
      atTop (𝓝 0) := tendsto_eLpNorm_ite_lt_sub
    (fun index => (sequence (indices index)).property.1.continuous.aestronglyMeasurable)
    (fun index => (continuous_gradient_of_mem (sequence (indices index)).property).aestronglyMeasurable)
    hvalueMem.aestronglyMeasurable hderivativeMem
    (hgradientsNorm.comp hindices.tendsto_atTop) hpointwise hlevel
  have hgradientConverges : Tendsto
      (fun index => ((hpositiveDerivativeMem index).mono_measure Measure.restrict_le_self).toLp
        (positiveDerivative index)) atTop (𝓝 (H1Graph.gradL test.val)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    exact htruncatedConverges.congr fun index => eLpNorm_congr_ae
      ((((hpositiveDerivativeMem index).mono_measure Measure.restrict_le_self).coeFn_toLp.symm).sub
        hlimitField)
  have hpairingConverges : Tendsto
      (fun index => inner ℝ flux
        (((hpositiveDerivativeMem index).mono_measure Measure.restrict_le_self).toLp
          (positiveDerivative index))) atTop (𝓝 (inner ℝ flux (H1Graph.gradL test.val))) :=
    (tendsto_const_nhds (x := flux)).inner hgradientConverges
  exact ge_of_tendsto' hpairingConverges hpositivePairing

end

end JSPPenrose
