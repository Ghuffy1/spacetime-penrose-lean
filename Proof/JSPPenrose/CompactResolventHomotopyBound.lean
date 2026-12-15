module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
An asymptotically homogeneous source and a compact linear resolvent have
bounded homotopy solutions whenever the homogeneous equation has only
the zero solution. The bounded error may include a fixed lift,
regularizer and forcing term. This criterion yields an H1 bound directly.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology NNReal

namespace JSPPenrose

variable {H L : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

theorem exists_homotopy_bound_of_compact_resolvent
    (resolvent : L →L[ℝ] H) (hcompact : IsCompactOperator resolvent)
    (source homogeneous : H → L)
    {lipschitz : ℝ≥0} (hhomogeneous : LipschitzWith lipschitz homogeneous)
    (hzero : homogeneous 0 = 0)
    (hscaling : ∀ scalar : ℝ, 0 ≤ scalar → ∀ value : H,
      homogeneous (scalar • value) = scalar • homogeneous value)
    (error : ℝ) (herror : 0 ≤ error)
    (happroximation : ∀ value, ‖source value - homogeneous value‖ ≤ error)
    (hunique : ∀ value : H, ∀ scale ∈ Icc (0 : ℝ) 1,
      value = scale • resolvent (homogeneous value) → value = 0) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ value : H, ∀ scale ∈ Icc (0 : ℝ) 1,
      value = scale • resolvent (source value) → ‖value‖ ≤ bound := by
  classical
  by_contra! hnot
  have hsequence (index : ℕ) : ∃ value : H, ∃ scale ∈ Icc (0 : ℝ) 1,
      value = scale • resolvent (source value) ∧ (index : ℝ) + 1 < ‖value‖ :=
    hnot ((index : ℝ) + 1) (by positivity)
  choose values scales hscales hequations hlarge using hsequence
  let size (index : ℕ) : ℝ := ‖values index‖
  have hsize (index : ℕ) : 0 < size index := lt_trans (by positivity) (hlarge index)
  have hsizeOne (index : ℕ) : 1 ≤ size index := by
    have h := hlarge index
    dsimp only [size]
    linarith [Nat.cast_nonneg (α := ℝ) index]
  let normalized (index : ℕ) : H := (size index)⁻¹ • values index
  let normalizedSource (index : ℕ) : L := (size index)⁻¹ • source (values index)
  have hnormalizedNorm (index : ℕ) : ‖normalized index‖ = 1 := by
    change ‖(size index)⁻¹ • values index‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsize index))]
    exact inv_mul_cancel₀ (hsize index).ne'
  have hsourceBound (index : ℕ) : ‖normalizedSource index‖ ≤ (lipschitz : ℝ) + error := by
    have hmain : ‖homogeneous (values index)‖ ≤ (lipschitz : ℝ) * size index := by
      have h := hhomogeneous.dist_le_mul (values index) 0
      simpa only [hzero, dist_zero_right] using h
    have hsum : ‖source (values index)‖ ≤ error + (lipschitz : ℝ) * size index := by
      calc
        ‖source (values index)‖ ≤ ‖source (values index) - homogeneous (values index)‖ +
            ‖homogeneous (values index)‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            (source (values index) - homogeneous (values index)) (homogeneous (values index))
        _ ≤ error + (lipschitz : ℝ) * size index := add_le_add (happroximation _) hmain
    change ‖(size index)⁻¹ • source (values index)‖ ≤ (lipschitz : ℝ) + error
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsize index))]
    calc
      (size index)⁻¹ * ‖source (values index)‖ ≤
          (size index)⁻¹ * (error + (lipschitz : ℝ) * size index) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (hsize index).le)
      _ = (lipschitz : ℝ) + error / size index := by
        field_simp [(hsize index).ne']
        <;> ring
      _ ≤ (lipschitz : ℝ) + error := by
        gcongr
        exact div_le_self herror (hsizeOne index)
  let sourceBall := closedBall (0 : L) ((lipschitz : ℝ) + error)
  let compactImage := closure (resolvent '' sourceBall)
  have hcompactImage : IsCompact compactImage := hcompact.isCompact_closure_image_closedBall _
  have hpairs (index : ℕ) : (scales index, resolvent (normalizedSource index)) ∈
      Icc (0 : ℝ) 1 ×ˢ compactImage :=
    ⟨hscales index, subset_closure (mem_image_of_mem resolvent
      (mem_closedBall_zero_iff.mpr (hsourceBound index)))⟩
  obtain ⟨limitPair, hlimitPair, indices, hindices, hpairsLimit⟩ :=
    (isCompact_Icc.prod hcompactImage).tendsto_subseq hpairs
  let limit : H := limitPair.1 • limitPair.2
  have hscaleLimit : Tendsto (scales ∘ indices) atTop (𝓝 limitPair.1) :=
    (continuous_fst.tendsto limitPair).comp hpairsLimit
  have himageLimit : Tendsto (fun index => resolvent (normalizedSource (indices index)))
      atTop (𝓝 limitPair.2) := (continuous_snd.tendsto limitPair).comp hpairsLimit
  have hnormalizedEquation (index : ℕ) :
      normalized index = scales index • resolvent (normalizedSource index) := by
    change (size index)⁻¹ • values index = scales index • resolvent ((size index)⁻¹ • source (values index))
    nth_rw 1 [hequations index]
    rw [map_smul]
    exact smul_comm _ _ _
  have hnormalizedLimit : Tendsto (normalized ∘ indices) atTop (𝓝 limit) := by
    have h := hscaleLimit.smul himageLimit
    simpa only [Function.comp_def, ← hnormalizedEquation] using h
  have hnormLimit : ‖limit‖ = 1 := by
    have h := continuous_norm.tendsto limit |>.comp hnormalizedLimit
    have hconstant : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖limit‖) := by
      simpa only [Function.comp_def, hnormalizedNorm] using h
    exact tendsto_nhds_unique hconstant tendsto_const_nhds
  have hinverseLimit : Tendsto (fun index => (size (indices index))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun index => inv_nonneg.mpr (hsize _).le) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hindices.tendsto_atTop)
    intro index
    simpa only [Function.comp_apply, one_div] using
      (one_div_le_one_div_of_le (by positivity : 0 < (indices index : ℝ) + 1) (hlarge _).le)
  have herrorBound (index : ℕ) :
      ‖normalizedSource index - homogeneous (normalized index)‖ ≤ error / size index := by
    change ‖(size index)⁻¹ • source (values index) -
      homogeneous ((size index)⁻¹ • values index)‖ ≤ error / size index
    rw [hscaling _ (inv_nonneg.mpr (hsize index).le),
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsize index))]
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left (happroximation (values index)) (inv_nonneg.mpr (hsize index).le)
  have herrorLimit : Tendsto (fun index => normalizedSource (indices index) -
      homogeneous (normalized (indices index))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun index => herrorBound (indices index))
      (by simpa only [div_eq_mul_inv, mul_zero] using hinverseLimit.const_mul error)
  have hhomogeneousLimit : Tendsto (fun index => homogeneous (normalized (indices index)))
      atTop (𝓝 (homogeneous limit)) := hhomogeneous.continuous.tendsto limit |>.comp hnormalizedLimit
  have hsourceLimit : Tendsto (fun index => normalizedSource (indices index))
      atTop (𝓝 (homogeneous limit)) := by
    have h := herrorLimit.add hhomogeneousLimit
    simpa only [sub_add_cancel, zero_add] using h
  have himage : limitPair.2 = resolvent (homogeneous limit) :=
    tendsto_nhds_unique himageLimit (resolvent.continuous.tendsto _ |>.comp hsourceLimit)
  have hlimitEquation : limit = limitPair.1 • resolvent (homogeneous limit) := by
    change limitPair.1 • limitPair.2 = limitPair.1 • resolvent (homogeneous limit)
    rw [himage]
  have hlimitZero := hunique limit limitPair.1 hlimitPair.1 hlimitEquation
  rw [hlimitZero, norm_zero] at hnormLimit
  exact zero_ne_one hnormLimit

end JSPPenrose
