module

public import JSPPenrose.ConstantTraceConstraints
public import Mathlib.Topology.Order.Compact

/-!
A strictly positive original energy margin on a compact set gives a
uniform positive margin for sufficiently small signed constant-trace shifts.
-/

@[expose] public section

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Set
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_uniform_traceShift_energy_margin (data : SmoothInitialData M)
    {region : Set M} (hcompact : IsCompact region)
    (hstrict : ∀ x ∈ region,
      Real.sqrt (data.intrinsicMomentumNormSq x) < data.intrinsicEnergyDensity x) :
    ∃ δ > 0, ∃ margin > 0, ∀ (sign : HorizonSign) (c : ℝ), |c| < δ →
      ∀ x ∈ region,
        Real.sqrt ((data.traceShift sign c).intrinsicMomentumNormSq x) + margin ≤
          (data.traceShift sign c).intrinsicEnergyDensity x := by
  have htraceSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (data.intrinsicTrace data.secondFundamentalForm) :=
    fun x => data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := x))
  have hmarginContinuous : Continuous (fun x => data.intrinsicEnergyDensity x -
      Real.sqrt (data.intrinsicMomentumNormSq x)) :=
    data.intrinsicEnergyDensity_smooth.continuous.sub
      (Real.continuous_sqrt.comp data.intrinsicMomentumNormSq_smooth.continuous)
  obtain ⟨originalMargin, hmarginPositive, hmargin⟩ :=
    hcompact.exists_forall_le' hmarginContinuous.continuousOn
      (fun x hx => sub_pos.mpr (hstrict x hx))
  obtain ⟨traceBound, htraceBound⟩ :=
    hcompact.bddAbove_image htraceSmooth.continuous.abs.continuousOn
  let bound := max traceBound 0
  have hbound : 0 ≤ bound := le_max_right _ _
  have hboundPositive : 0 < bound + 1 := by linarith
  have htrace : ∀ x ∈ region,
      |data.intrinsicTrace data.secondFundamentalForm x| ≤ bound := by
    intro x hx
    exact (htraceBound (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  let δ := (originalMargin / 2) / (bound + 1)
  have hδ : 0 < δ := div_pos (half_pos hmarginPositive) hboundPositive
  refine ⟨δ, hδ, originalMargin / 2, half_pos hmarginPositive, ?_⟩
  intro sign c hc x hx
  have hsignedTrace : |sign.factor * data.intrinsicTrace data.secondFundamentalForm x| ≤ bound := by
    cases sign <;> simpa [HorizonSign.factor] using htrace x hx
  have hproduct : |c| * (bound + 1) < originalMargin / 2 :=
    (lt_div_iff₀ hboundPositive).mp hc
  have hloss : c * (sign.factor * data.intrinsicTrace data.secondFundamentalForm x) <
      originalMargin / 2 := by
    calc
      c * (sign.factor * data.intrinsicTrace data.secondFundamentalForm x) ≤
          |c * (sign.factor * data.intrinsicTrace data.secondFundamentalForm x)| := le_abs_self _
      _ = |c| * |sign.factor * data.intrinsicTrace data.secondFundamentalForm x| := abs_mul _ _
      _ ≤ |c| * bound := mul_le_mul_of_nonneg_left hsignedTrace (abs_nonneg c)
      _ ≤ |c| * (bound + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
      _ < originalMargin / 2 := hproduct
  rw [data.traceShift_momentumNormSq, data.traceShift_energy]
  have hm := hmargin x hx
  nlinarith [sq_nonneg c]

theorem exists_traceShift_strict_dominant_energy_on_compact (data : SmoothInitialData M)
    {region : Set M} (hcompact : IsCompact region)
    (hstrict : ∀ x ∈ region,
      Real.sqrt (data.intrinsicMomentumNormSq x) < data.intrinsicEnergyDensity x) :
    ∃ δ > 0, ∀ (sign : HorizonSign) (c : ℝ), |c| < δ → ∀ x ∈ region,
      Real.sqrt ((data.traceShift sign c).intrinsicMomentumNormSq x) <
        (data.traceShift sign c).intrinsicEnergyDensity x := by
  obtain ⟨δ, hδ, margin, hmargin, hbound⟩ :=
    data.exists_uniform_traceShift_energy_margin hcompact hstrict
  refine ⟨δ, hδ, ?_⟩
  intro sign c hc x hx
  have h := hbound sign c hc x hx
  linarith

end

end JSPPenrose.SmoothInitialData
