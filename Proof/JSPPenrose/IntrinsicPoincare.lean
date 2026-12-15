module

public import JSPPenrose.IntrinsicScalarEnergy
public import JSPPenrose.GlobalGradientKernel
public import JSPPenrose.CompactVariationalResolvent
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
Poincare and coercivity on the actual intrinsic H1 completion of smooth
mixed-boundary generators. Compactness of the actual value map is the
only functional-analytic input beyond the metric and end geometry.

Failure of Poincare on smooth generators gives value norm one and
gradient energy tending to zero. Their intrinsic H1 norms stay bounded,
so compactness produces a value limit. The proved global gradient kernel
forces that limit to be zero, contradicting its norm. The resulting
closed inequality extends by density to the completion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicPoincareMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicPoincareBorelSpace : BorelSpace M := ⟨rfl⟩

namespace IntrinsicH1

theorem dirichletForm_coe_self
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (function : EnergyGenerator data domain hcompact) :
    dirichletForm data hcompact (function : IntrinsicH1 data domain hcompact) function =
      ∫ point, data.tangentNorm point
        (data.gradient (EnergyGenerator.toSmooth data hcompact function) point) ^ 2 ∂data.volume := by
  rw [dirichletForm_coe]
  apply integral_congr_ae
  exact Eventually.of_forall fun point =>
    (data.tangentNorm_sq point
      (data.gradient (EnergyGenerator.toSmooth data hcompact function) point)).symm

theorem generator_norm_sq
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (function : EnergyGenerator data domain hcompact) :
    ‖function‖ ^ 2 = ‖EnergyGenerator.valueLp data hcompact function‖ ^ 2 +
      dirichletForm data hcompact (function : IntrinsicH1 data domain hcompact) function := by
  rw [dirichletForm_self, valueMap_coe, UniformSpace.Completion.norm_coe]
  ring

private theorem exists_generator_poincare [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (hcompactValue : IsCompactOperator
      (valueMap data (domain := interior (endChart.outerTail radius)ᶜ) hcompact)) :
    ∃ constant : ℝ, 0 < constant ∧
      ∀ function : EnergyGenerator data (interior (endChart.outerTail radius)ᶜ) hcompact,
        ‖EnergyGenerator.valueLp data hcompact function‖ ^ 2 ≤
          constant * dirichletForm data hcompact
            (function : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact) function := by
  classical
  let domain := interior (endChart.outerTail radius)ᶜ
  let Core := EnergyGenerator data domain hcompact
  let Completion := IntrinsicH1 data domain hcompact
  let embed : Core →L[ℝ] Completion := UniformSpace.Completion.toComplL
  have hembed (function : Core) : embed function = (function : Completion) := rfl
  have hvalueEmbed (function : Core) : valueMap data hcompact (embed function) =
      EnergyGenerator.valueLp data hcompact function := by
    rw [hembed]
    exact valueMap_coe data hcompact function
  have henergyEmbed (function : Core) : dirichletForm data hcompact (embed function) (embed function) =
      ∫ point, data.tangentNorm point
        (data.gradient (EnergyGenerator.toSmooth data hcompact function) point) ^ 2 ∂data.volume := by
    rw [hembed]
    exact dirichletForm_coe_self data hcompact function
  let values : Completion →L[ℝ] Lp ℝ 2 data.volume := valueMap data hcompact
  let energy := dirichletForm data hcompact
  by_contra! hnot
  have hexists (index : ℕ) : ∃ function : Core,
      ((index : ℝ) + 1) * energy (embed function) (embed function) <
        ‖EnergyGenerator.valueLp data hcompact function‖ ^ 2 :=
    hnot ((index : ℝ) + 1) (by positivity)
  choose functions hlarge using hexists
  let size (index : ℕ) := ‖EnergyGenerator.valueLp data hcompact (functions index)‖
  have hsize (index : ℕ) : 0 < size index := by
    have henergy := dirichletForm_nonneg data hcompact (embed (functions index))
    have hpositive : 0 < size index ^ 2 :=
      (mul_nonneg (by positivity) henergy).trans_lt (hlarge index)
    have hnonzero : size index ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow two_ne_zero] at hpositive
      exact (lt_irrefl 0) hpositive
    exact lt_of_le_of_ne (norm_nonneg _) hnonzero.symm
  let normalized (index : ℕ) : Core := (size index)⁻¹ • functions index
  have hvalueNorm (index : ℕ) :
      ‖EnergyGenerator.valueLp data hcompact (normalized index)‖ = 1 := by
    change ‖EnergyGenerator.valueMap data hcompact ((size index)⁻¹ • functions index)‖ = 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsize index))]
    exact inv_mul_cancel₀ (hsize index).ne'
  have henergyScale (index : ℕ) :
      energy (embed (normalized index)) (embed (normalized index)) =
        (size index)⁻¹ ^ 2 * energy (embed (functions index)) (embed (functions index)) := by
    dsimp only [normalized]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (size index)⁻¹ * ((size index)⁻¹ *
      energy (embed (functions index)) (embed (functions index))) = _
    ring
  have henergyBound (index : ℕ) :
      energy (embed (normalized index)) (embed (normalized index)) ≤ 1 / ((index : ℝ) + 1) := by
    rw [henergyScale]
    have h := (hlarge index).le
    change ((index : ℝ) + 1) * energy (embed (functions index)) (embed (functions index)) ≤
      size index ^ 2 at h
    apply (le_div_iff₀ (by positivity : 0 < (index : ℝ) + 1)).mpr
    calc
      ((size index)⁻¹ ^ 2 * energy (embed (functions index)) (embed (functions index))) *
          ((index : ℝ) + 1) =
        (size index)⁻¹ ^ 2 * (((index : ℝ) + 1) *
          energy (embed (functions index)) (embed (functions index))) := by ring
      _ ≤ (size index)⁻¹ ^ 2 * size index ^ 2 :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (hsize index).ne', one_pow]
  have hnormalizedBound (index : ℕ) : ‖embed (normalized index)‖ ≤ 2 := by
    have henergyOne : energy (embed (normalized index)) (embed (normalized index)) ≤ 1 :=
      (henergyBound index).trans (by
        simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
          (show (1 : ℝ) ≤ (index : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg index)))
    have hnorm := generator_norm_sq data hcompact (normalized index)
    change ‖normalized index‖ ^ 2 = ‖EnergyGenerator.valueLp data hcompact (normalized index)‖ ^ 2 +
      energy (embed (normalized index)) (embed (normalized index)) at hnorm
    rw [hvalueNorm index] at hnorm
    change ‖(normalized index : IntrinsicH1 data domain hcompact)‖ ≤ 2
    rw [UniformSpace.Completion.norm_coe]
    nlinarith [norm_nonneg (normalized index)]
  have hcompactImage : IsCompact (closure (values '' closedBall (0 : Completion) 2)) :=
    hcompactValue.isCompact_closure_image_closedBall 2
  have hmember (index : ℕ) : values (embed (normalized index)) ∈
      closure (values '' closedBall (0 : Completion) 2) :=
    subset_closure (mem_image_of_mem values (mem_closedBall_zero_iff.mpr (hnormalizedBound index)))
  obtain ⟨limit, _hlimitMember, indices, hindices, hlimit⟩ := hcompactImage.tendsto_subseq hmember
  have hlimitNorm : ‖limit‖ = 1 := by
    have hnorm := (continuous_norm.tendsto limit).comp hlimit
    have hconstant : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖limit‖) := by
      have hnormValue (index : ℕ) : ‖values (embed (normalized (indices index)))‖ = 1 := by
        change ‖valueMap data hcompact (embed (normalized (indices index)))‖ = 1
        rw [hvalueEmbed, hvalueNorm]
      simpa only [Function.comp_def, hnormValue] using hnorm
    exact tendsto_nhds_unique hconstant tendsto_const_nhds
  have henergyLimit : Tendsto (fun index =>
      energy (embed (normalized index)) (embed (normalized index))) atTop (𝓝 0) :=
    squeeze_zero (fun index => dirichletForm_nonneg data hcompact _)
      henergyBound tendsto_one_div_add_atTop_nhds_zero_nat
  have hclassicalEnergy : Tendsto (fun index => ∫ point,
      data.tangentNorm point (data.gradient
        (EnergyGenerator.toSmooth data hcompact (normalized (indices index))) point) ^ 2 ∂data.volume)
      atTop (𝓝 0) := by
    have h := henergyLimit.comp hindices.tendsto_atTop
    simpa only [Function.comp_def, energy, henergyEmbed] using h
  have hclasses (index : ℕ) : (values (embed (normalized (indices index))) : M → ℝ)
      =ᵐ[data.volume] (EnergyGenerator.toSmooth data hcompact (normalized (indices index)) : M → ℝ) := by
    change (valueMap data hcompact (embed (normalized (indices index))) : M → ℝ)
      =ᵐ[data.volume] (EnergyGenerator.toSmooth data hcompact (normalized (indices index)) : M → ℝ)
    rw [hvalueEmbed]
    exact EnergyGenerator.valueLp_ae data hcompact (normalized (indices index))
  have hzero := zero_L2_limit_on_actual_truncation data endChart hdecay hcore radius hradius
    (fun index => EnergyGenerator.toSmooth data hcompact (normalized (indices index)))
    (fun index => values (embed (normalized (indices index)))) limit hclasses hlimit hclassicalEnergy
  rw [hzero, norm_zero] at hlimitNorm
  exact zero_ne_one hlimitNorm

theorem exists_poincare_of_compact_value_on_actual_truncation [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (hcompactValue : IsCompactOperator
      (valueMap data (domain := interior (endChart.outerTail radius)ᶜ) hcompact)) :
    ∃ constant : ℝ, 0 < constant ∧
      ∀ function : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
        ‖valueMap data hcompact function‖ ^ 2 ≤
          constant * dirichletForm data hcompact function function := by
  obtain ⟨constant, hconstant, hgenerators⟩ := exists_generator_poincare data endChart
    hdecay hcore radius hradius hcompact hcompactValue
  refine ⟨constant, hconstant, ?_⟩
  intro function
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro generator
    simpa only [valueMap_coe] using hgenerators generator

theorem dirichletForm_isCoercive_of_poincare
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (constant : ℝ) (hconstant : 0 < constant)
    (hpoincare : ∀ function : IntrinsicH1 data domain hcompact,
      ‖valueMap data hcompact function‖ ^ 2 ≤
        constant * dirichletForm data hcompact function function) :
    IsCoercive (dirichletForm data hcompact) := by
  refine ⟨(constant + 1)⁻¹, inv_pos.mpr (by linarith), ?_⟩
  intro function
  have hnorm : ‖function‖ ^ 2 ≤
      (constant + 1) * dirichletForm data hcompact function function := by
    have hp := hpoincare function
    rw [dirichletForm_self] at hp ⊢
    nlinarith
  calc
    (constant + 1)⁻¹ * ‖function‖ * ‖function‖ =
        ‖function‖ ^ 2 / (constant + 1) := by ring
    _ ≤ dirichletForm data hcompact function function :=
      (div_le_iff₀ (by linarith : 0 < constant + 1)).mpr (by simpa only [mul_comm] using hnorm)

theorem exists_compact_variational_resolvent_on_actual_truncation [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (hcompactValue : IsCompactOperator
      (valueMap data (domain := interior (endChart.outerTail radius)ᶜ) hcompact)) :
    ∃ constant : ℝ, 0 < constant ∧
      ∃ resolvent : Lp ℝ 2 data.volume →L[ℝ]
        IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
        IsCompactOperator resolvent ∧
        (∀ source test, dirichletForm data hcompact (resolvent source) test =
          inner ℝ source (valueMap data hcompact test)) ∧
        (∀ source function, (∀ test, dirichletForm data hcompact function test =
          inner ℝ source (valueMap data hcompact test)) → function = resolvent source) ∧
        ∀ source, ‖resolvent source‖ ≤ (constant + 1) * ‖source‖ := by
  obtain ⟨constant, hconstant, hpoincare⟩ := exists_poincare_of_compact_value_on_actual_truncation
    data endChart hdecay hcore radius hradius hcompact hcompactValue
  have hcoercive := dirichletForm_isCoercive_of_poincare data hcompact constant hconstant hpoincare
  let resolvent := ClosedGraphVariational.variationalResolvent
    (dirichletForm data hcompact) hcoercive (valueMap data hcompact)
  have hequation (source : Lp ℝ 2 data.volume)
      (test : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact) :
      dirichletForm data hcompact (resolvent source) test = inner ℝ source (valueMap data hcompact test) :=
    ClosedGraphVariational.variationalResolvent_equation _ _ _ source test
  refine ⟨constant, hconstant, resolvent,
    ClosedGraphVariational.variationalResolvent_isCompact _ _ _ hcompactValue,
    hequation, ?_, ?_⟩
  · intro source function hfunction
    exact ClosedGraphVariational.variationalResolvent_unique _ _ _ source function hfunction
  · intro source
    have hnorm : ‖resolvent source‖ ^ 2 ≤ (constant + 1) *
        dirichletForm data hcompact (resolvent source) (resolvent source) := by
      have hp := hpoincare (resolvent source)
      rw [dirichletForm_self] at hp ⊢
      nlinarith
    rw [hequation] at hnorm
    have hinner : inner ℝ source (valueMap data hcompact (resolvent source)) ≤
        ‖source‖ * ‖resolvent source‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (valueMap_norm_le data hcompact _) (norm_nonneg _))
    have hquadratic : ‖resolvent source‖ ^ 2 ≤
        ((constant + 1) * ‖source‖) * ‖resolvent source‖ := by
      calc
        _ ≤ (constant + 1) * inner ℝ source (valueMap data hcompact (resolvent source)) := hnorm
        _ ≤ (constant + 1) * (‖source‖ * ‖resolvent source‖) :=
          mul_le_mul_of_nonneg_left hinner (by linarith)
        _ = _ := by ring
    by_cases hzero : ‖resolvent source‖ = 0
    · rw [hzero]
      positivity
    · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))).mp
      calc
        ‖resolvent source‖ * ‖resolvent source‖ = ‖resolvent source‖ ^ 2 := by ring
        _ ≤ ((constant + 1) * ‖source‖) * ‖resolvent source‖ := hquadratic
        _ = ‖resolvent source‖ * ((constant + 1) * ‖source‖) := mul_comm _ _

end IntrinsicH1

end JSPPenrose.ManifoldMixedGraph

end
