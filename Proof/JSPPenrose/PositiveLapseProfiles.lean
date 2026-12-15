import JSPPenrose.CollarBoundedScale
import JSPPenrose.SearchPositiveLapse

/-! Uniform collar profiles with arbitrarily small lapse scale for the prescribed intrinsic drift. -/


set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField
open JSPPenrose.FixedProfileJet.ExhaustionData

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [Nonempty S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

omit [T2Space M] [T2Space S] [Nonempty S] in
theorem exists_bounded_collar_profiles_of_lapse
    (normal : surface.UnitNormalField data) (sign : HorizonSign)
    (hlapse : PositiveLapse normal sign)
    (initial : S → ℝ) (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (scaleBound : ℝ) (hscaleBound : 0 < scaleBound)
    (tolerance : ℝ) (htolerance : 0 < tolerance) :
    ∃ first second : S → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second ∧
      (∀ point, 0 < first point) ∧ (∀ point, 0 < second point) ∧
      ∃ gap terminal scale height length regularizer : ℝ,
        0 < gap ∧ 0 < terminal ∧ 0 < scale ∧ scale < scaleBound ∧ 0 < height ∧ 0 < length ∧ length < 1 / 8 ∧
        0 < regularizer ∧ height * length ≤ 1 ∧
        (∀ point : S, 1 ≤ terminal - initial point ∧ 1 ≤ (terminal + initial point) / 2) ∧
        ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
          (1 + tolerance)⁻¹ ^ 2 ≤
            Real.exp (2 * collarFactor first second initial terminal length scale (point, time)) ∧
          gap / 2 ≤ collarNullEnergy surface data (normal.signedStabilityDrift sign)
            first second initial terminal length scale time point ∧
          gap / 4 ≤ collarNullEnergy surface data (normal.signedStabilityDrift sign)
              first second initial terminal length scale time point -
            collarNormalMomentum surface data (normal.signedStabilityDrift sign)
              first second initial terminal height length regularizer scale time point -
            Real.sqrt ((collarNormalMomentum surface data (normal.signedStabilityDrift sign)
                first second initial terminal height length regularizer scale time point) ^ 2 +
              (collarTangentialMomentumSize surface data (normal.signedStabilityDrift sign)
                first second initial terminal length scale time point) ^ 2) := by
  obtain ⟨gap, hgap, first, second, firstValue, secondValue,
      hfirst, hsecond, hfirstPositive, hsecondPositive, _hfirstValue, _hsecondValue,
      _hfirstEquation, _hsecondEquation, _hjoint, _hpositive, hlower⟩ :=
    hlapse
  obtain ⟨terminal, scale, height, length, regularizer, hterminal, hscale, hscaleBounded, hheight,
      hlength, hlengthSmall, hregularizer, hheightLength, hterminalBound, hmargin⟩ :=
    exists_concrete_collar_parameter_margin_below surface data (normal.signedStabilityDrift sign)
      first second initial (normal.signedStabilityDrift_smooth sign) hfirst hsecond hinitial
      hfirstPositive hsecondPositive scaleBound hscaleBound gap tolerance hgap htolerance
      (fun parameter hparameter point => hlower parameter hparameter.1 hparameter.2 point)
  exact ⟨first, second, hfirst, hsecond, hfirstPositive, hsecondPositive,
    gap, terminal, scale, height, length, regularizer, hgap, hterminal, hscale, hscaleBounded,
    hheight, hlength, hlengthSmall, hregularizer, hheightLength, hterminalBound, hmargin⟩


omit [T2Space M] [T2Space S] in
theorem exists_fitting_collar_profiles_of_lapse
    (normal : surface.UnitNormalField data) (sign : HorizonSign)
    (hlapse : PositiveLapse normal sign)
    (initial : S → ℝ) (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (lapseBound : ℝ) (hlapseBound : 0 < lapseBound)
    (tolerance : ℝ) (htolerance : 0 < tolerance) :
    ∃ first second : S → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second ∧
      (∀ point, 0 < first point) ∧ (∀ point, 0 < second point) ∧
      ∃ gap terminal scale height length regularizer : ℝ,
        0 < gap ∧ 0 < terminal ∧ 0 < scale ∧ scale < lapseBound ∧
        (∀ point, collarLapse first second scale (point, 0) < lapseBound) ∧ 0 < height ∧ 0 < length ∧ length < 1 / 8 ∧
        0 < regularizer ∧ height * length ≤ 1 ∧
        (∀ point : S, 1 ≤ terminal - initial point ∧ 1 ≤ (terminal + initial point) / 2) ∧
        ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
          (1 + tolerance)⁻¹ ^ 2 ≤
            Real.exp (2 * collarFactor first second initial terminal length scale (point, time)) ∧
          gap / 2 ≤ collarNullEnergy surface data (normal.signedStabilityDrift sign)
            first second initial terminal length scale time point ∧
          gap / 4 ≤ collarNullEnergy surface data (normal.signedStabilityDrift sign)
              first second initial terminal length scale time point -
            collarNormalMomentum surface data (normal.signedStabilityDrift sign)
              first second initial terminal height length regularizer scale time point -
            Real.sqrt ((collarNormalMomentum surface data (normal.signedStabilityDrift sign)
                first second initial terminal height length regularizer scale time point) ^ 2 +
              (collarTangentialMomentumSize surface data (normal.signedStabilityDrift sign)
                first second initial terminal length scale time point) ^ 2) := by
  obtain ⟨gap, hgap, first, second, firstValue, secondValue,
      hfirst, hsecond, hfirstPositive, hsecondPositive, _hfirstValue, _hsecondValue,
      _hfirstEquation, _hsecondEquation, _hjoint, _hpositive, hlower⟩ :=
    hlapse
  obtain ⟨maximizer, _, hmaximum⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set S).Nonempty) hfirst.continuous.abs.continuousOn
  let bound := |first maximizer| + 1
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hfirstBound (point : S) : first point ≤ bound := by
    have h := (le_abs_self (first point)).trans (hmaximum (mem_univ point))
    dsimp only [bound]
    linarith
  let scaleBound := min lapseBound (lapseBound / bound)
  have hscaleBound : 0 < scaleBound := lt_min hlapseBound (div_pos hlapseBound hbound)
  obtain ⟨terminal, scale, height, length, regularizer, hterminal, hscale, hscaleBounded, hheight,
      hlength, hlengthSmall, hregularizer, hheightLength, hterminalBound, hmargin⟩ :=
    exists_concrete_collar_parameter_margin_below surface data (normal.signedStabilityDrift sign)
      first second initial (normal.signedStabilityDrift_smooth sign) hfirst hsecond hinitial
      hfirstPositive hsecondPositive scaleBound hscaleBound gap tolerance hgap htolerance
      (fun parameter hparameter point => hlower parameter hparameter.1 hparameter.2 point)
  have hscaleLapse : scale < lapseBound := hscaleBounded.trans_le (min_le_left _ _)
  have hlapseFits (point : S) : collarLapse first second scale (point, 0) < lapseBound := by
    rw [collarLapse_initial first second scale hfirstPositive point]
    have hproduct : scale * bound < lapseBound :=
      (lt_div_iff₀ hbound).mp (hscaleBounded.trans_le (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left (hfirstBound point) hscale.le).trans_lt hproduct
  exact ⟨first, second, hfirst, hsecond, hfirstPositive, hsecondPositive,
    gap, terminal, scale, height, length, regularizer, hgap, hterminal, hscale, hscaleLapse, hlapseFits,
    hheight, hlength, hlengthSmall, hregularizer, hheightLength, hterminalBound, hmargin⟩


end

end JSPPenrose.EmbeddedSurface.UnitNormalField
