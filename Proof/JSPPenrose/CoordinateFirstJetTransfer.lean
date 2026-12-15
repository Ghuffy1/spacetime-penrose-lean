module

public import JSPPenrose.ScalarC1Compactness
public import JSPPenrose.CoordinateConstraints
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
A fixed C2 coordinate change transfers uniform C1 and one-half Hölder
derivative estimates. All constants depend only on the coordinate change
and the compact source region before the scalar is chosen.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

theorem exists_uniform_firstJet_transfer
    (region target : Set SpatialPoint) (hcompact : IsCompact region)
    (hconvex : Convex ℝ region) (hunique : UniqueDiffOn ℝ region)
    (change : SpatialPoint → SpatialPoint) (hchange : ContDiffOn ℝ 2 change region)
    (hmaps : MapsTo change region target) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : SpatialPoint → ℝ),
      ContDiffOn ℝ 1 function target → ∀ bound : ℝ, 0 ≤ bound →
      (∀ point ∈ target, ‖scalarFirstJetWithin target function point‖ ≤ bound) →
      (∀ first ∈ target, ∀ last ∈ target,
        dist (fderivWithin ℝ function target first) (fderivWithin ℝ function target last) ≤
          bound * dist first last ^ (1 / 2 : ℝ)) →
      ContDiffOn ℝ 1 (function ∘ change) region ∧
        (∀ point ∈ region, ‖scalarFirstJetWithin region (function ∘ change) point‖ ≤ constant * bound) ∧
        ∀ first ∈ region, ∀ last ∈ region,
          dist (fderivWithin ℝ (function ∘ change) region first)
            (fderivWithin ℝ (function ∘ change) region last) ≤
              constant * bound * dist first last ^ (1 / 2 : ℝ) := by
  let derivative := fderivWithin ℝ change region
  have hderivative : ContDiffOn ℝ 1 derivative region :=
    hchange.fderivWithin hunique (by norm_num)
  obtain ⟨firstBound, hfirstBound⟩ := hcompact.exists_bound_of_continuousOn hderivative.continuousOn
  obtain ⟨secondBound, hsecondBound⟩ := hcompact.exists_bound_of_continuousOn
    (hderivative.continuousOn_fderivWithin hunique le_rfl)
  let firstConstant := max 1 firstBound
  let secondConstant := max 0 secondBound
  let diameterRoot := (Metric.diam region) ^ (1 / 2 : ℝ)
  let constant := 1 + firstConstant + firstConstant * firstConstant ^ (1 / 2 : ℝ) +
    secondConstant * diameterRoot
  have hfirstPositive : 0 < firstConstant := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsecondNonnegative : 0 ≤ secondConstant := le_max_left _ _
  have hdiameterRoot : 0 ≤ diameterRoot := Real.rpow_nonneg Metric.diam_nonneg _
  have hfirstRoot : 0 ≤ firstConstant ^ (1 / 2 : ℝ) := Real.rpow_nonneg hfirstPositive.le _
  have hconstant : 0 ≤ constant := by
    dsimp [constant]
    exact add_nonneg (add_nonneg (add_nonneg zero_le_one hfirstPositive.le)
      (mul_nonneg hfirstPositive.le hfirstRoot)) (mul_nonneg hsecondNonnegative hdiameterRoot)
  have hfirstNorm (point : SpatialPoint) (hpoint : point ∈ region) :
      ‖derivative point‖ ≤ firstConstant := (hfirstBound point hpoint).trans (le_max_right _ _)
  have hchangeLipschitz (first : SpatialPoint) (hfirst : first ∈ region)
      (last : SpatialPoint) (hlast : last ∈ region) :
      dist (change first) (change last) ≤ firstConstant * dist first last := by
    simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderivWithin_le
      ((hchange.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableOn one_ne_zero)
      hfirstNorm hconvex hlast hfirst
  have hderivativeLipschitz (first : SpatialPoint) (hfirst : first ∈ region)
      (last : SpatialPoint) (hlast : last ∈ region) :
      ‖derivative first - derivative last‖ ≤ secondConstant * dist first last := by
    simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderivWithin_le
      hderivative.differentiableOn_one
      (fun point hpoint => (hsecondBound point hpoint).trans (le_max_right _ _))
      hconvex hlast hfirst
  have hlinearHolder (first : SpatialPoint) (hfirst : first ∈ region)
      (last : SpatialPoint) (hlast : last ∈ region) :
      dist first last ≤ diameterRoot * dist first last ^ (1 / 2 : ℝ) := by
    have hdist := Metric.dist_le_diam_of_mem hcompact.isBounded hfirst hlast
    have hroot := Real.rpow_le_rpow dist_nonneg hdist (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hfactor : dist first last ^ (1 / 2 : ℝ) * dist first last ^ (1 / 2 : ℝ) =
        dist first last := by
      rw [← Real.rpow_add' dist_nonneg (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    calc
      dist first last = dist first last ^ (1 / 2 : ℝ) * dist first last ^ (1 / 2 : ℝ) := hfactor.symm
      _ ≤ diameterRoot * dist first last ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg dist_nonneg _)
  refine ⟨constant, hconstant, ?_⟩
  intro function hsmooth bound hbound hjet hholder
  have hcomposition : ContDiffOn ℝ 1 (function ∘ change) region :=
    hsmooth.comp (hchange.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hmaps
  have hformula (point : SpatialPoint) (hpoint : point ∈ region) :
      fderivWithin ℝ (function ∘ change) region point =
        (fderivWithin ℝ function target (change point)).comp (derivative point) :=
    fderivWithin_comp point (hsmooth.differentiableOn_one _ (hmaps hpoint))
      ((hchange.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableOn_one point hpoint)
      hmaps (hunique point hpoint)
  have hfunctionNorm (point : SpatialPoint) (hpoint : point ∈ target) :
      ‖function point‖ ≤ bound :=
    (norm_fst_le (scalarFirstJetWithin target function point)).trans (hjet point hpoint)
  have hfunctionDerivativeNorm (point : SpatialPoint) (hpoint : point ∈ target) :
      ‖fderivWithin ℝ function target point‖ ≤ bound :=
    (norm_snd_le (scalarFirstJetWithin target function point)).trans (hjet point hpoint)
  refine ⟨hcomposition, ?_, ?_⟩
  · intro point hpoint
    change max ‖function (change point)‖ ‖fderivWithin ℝ (function ∘ change) region point‖ ≤ _
    apply max_le
    · exact (hfunctionNorm _ (hmaps hpoint)).trans (by
        have : 1 ≤ constant := by
          dsimp [constant]
          nlinarith [mul_nonneg hfirstPositive.le hfirstRoot,
            mul_nonneg hsecondNonnegative hdiameterRoot]
        nlinarith)
    · rw [hformula point hpoint]
      calc
        _ ≤ ‖fderivWithin ℝ function target (change point)‖ * ‖derivative point‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ bound * firstConstant := mul_le_mul (hfunctionDerivativeNorm _ (hmaps hpoint))
          (hfirstNorm point hpoint) (norm_nonneg _) hbound
        _ ≤ constant * bound := by
          have : firstConstant ≤ constant := by
            dsimp [constant]
            nlinarith [mul_nonneg hfirstPositive.le hfirstRoot,
              mul_nonneg hsecondNonnegative hdiameterRoot]
          nlinarith
  · intro first hfirst last hlast
    let A := fderivWithin ℝ function target (change first)
    let B := fderivWithin ℝ function target (change last)
    have hsplit : A.comp (derivative first) - B.comp (derivative last) =
        (A - B).comp (derivative first) + B.comp (derivative first - derivative last) := by
      ext vector
      simp only [_root_.sub_apply, _root_.add_apply,
        ContinuousLinearMap.comp_apply, map_sub]
      abel
    have hchangeRoot : dist (change first) (change last) ^ (1 / 2 : ℝ) ≤
        firstConstant ^ (1 / 2 : ℝ) * dist first last ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ (firstConstant * dist first last) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow dist_nonneg (hchangeLipschitz first hfirst last hlast) (by norm_num)
        _ = _ := Real.mul_rpow hfirstPositive.le dist_nonneg
    have hderivativeDifference : ‖A - B‖ ≤
        bound * (firstConstant ^ (1 / 2 : ℝ) * dist first last ^ (1 / 2 : ℝ)) := by
      have h : ‖A - B‖ ≤ bound * dist (change first) (change last) ^ (1 / 2 : ℝ) := by
        simpa only [A, B, dist_eq_norm] using
          hholder (change first) (hmaps hfirst) (change last) (hmaps hlast)
      exact h.trans (mul_le_mul_of_nonneg_left hchangeRoot hbound)
    rw [hformula first hfirst, hformula last hlast, dist_eq_norm]
    change ‖A.comp (derivative first) - B.comp (derivative last)‖ ≤ _
    rw [hsplit]
    calc
      _ ≤ ‖(A - B).comp (derivative first)‖ + ‖B.comp (derivative first - derivative last)‖ :=
        norm_add_le _ _
      _ ≤ ‖A - B‖ * ‖derivative first‖ + ‖B‖ * ‖derivative first - derivative last‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ (bound * (firstConstant ^ (1 / 2 : ℝ) * dist first last ^ (1 / 2 : ℝ))) * firstConstant +
          bound * (secondConstant * dist first last) :=
        add_le_add
          (mul_le_mul hderivativeDifference (hfirstNorm first hfirst) (norm_nonneg _) (by positivity))
          (mul_le_mul (hfunctionDerivativeNorm _ (hmaps hlast))
            (hderivativeLipschitz first hfirst last hlast) (norm_nonneg _) hbound)
      _ ≤ (bound * (firstConstant ^ (1 / 2 : ℝ) * dist first last ^ (1 / 2 : ℝ))) * firstConstant +
          bound * (secondConstant * (diameterRoot * dist first last ^ (1 / 2 : ℝ))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hlinearHolder first hfirst last hlast) hsecondNonnegative) hbound)
      _ ≤ constant * bound * dist first last ^ (1 / 2 : ℝ) := by
        have hnonnegative : 0 ≤ (1 + firstConstant) * bound * dist first last ^ (1 / 2 : ℝ) :=
          mul_nonneg (mul_nonneg (by linarith only [hfirstPositive]) hbound)
            (Real.rpow_nonneg dist_nonneg _)
        dsimp [constant]
        nlinarith only [hnonnegative]

end

end JSPPenrose
