module

public import JSPPenrose.LocalSmoothInverse
public import JSPPenrose.MinimumHessian
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
A smooth curve in the exact affine moving level set. A two-variable local
inverse solves for displacement along a prescribed transverse direction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped Topology ContDiff

private def levelCurveLinearEquiv (normalDerivative value : ℝ) (hnonzero : normalDerivative ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (show (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) from {
    toFun := fun pair => (pair.1, -value * pair.1 + normalDerivative * pair.2)
    invFun := fun pair => (pair.1, (pair.2 + value * pair.1) / normalDerivative)
    left_inv := by
      intro pair
      apply Prod.ext
      · rfl
      · dsimp only
        field_simp
        ring
    right_inv := by
      intro pair
      apply Prod.ext
      · rfl
      · dsimp only
        field_simp
        ring
    map_add' := by
      intro first second
      apply Prod.ext
      · rfl
      · change -value * (first.1 + second.1) + normalDerivative * (first.2 + second.2) =
          (-value * first.1 + normalDerivative * first.2) +
            (-value * second.1 + normalDerivative * second.2)
        ring
    map_smul' := by
      intro scalar pair
      apply Prod.ext
      · rfl
      · change -value * (scalar * pair.1) + normalDerivative * (scalar * pair.2) =
          scalar * (-value * pair.1 + normalDerivative * pair.2)
        ring
  }).toContinuousLinearEquiv

theorem exists_smooth_moving_level_curve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (function perturbation : E → ℝ) (domain : Set E) (hopen : IsOpen domain)
    (hfunction : ContDiffOn ℝ ∞ function domain) (hperturbation : ContDiffOn ℝ ∞ perturbation domain)
    (point direction : E) (hpoint : point ∈ domain)
    (hregular : fderiv ℝ function point direction ≠ 0) :
    ∃ curve : ℝ → E, curve 0 = point ∧ ContDiffAt ℝ ∞ curve 0 ∧
      HasDerivAt curve
        ((perturbation point / fderiv ℝ function point direction) • direction) 0 ∧
      ∀ᶠ parameter in 𝓝 (0 : ℝ), curve parameter ∈ domain ∧
        function (curve parameter) - parameter * perturbation (curve parameter) = function point := by
  let line : ℝ × ℝ → E := fun pair => point + pair.2 • direction
  let transform : ℝ × ℝ → ℝ × ℝ := fun pair =>
    (pair.1, function (line pair) - pair.1 * perturbation (line pair))
  let allowed := line ⁻¹' domain
  have hline : ContDiff ℝ ∞ line := by
    change ContDiff ℝ ∞ (fun pair : ℝ × ℝ => point + pair.2 • direction)
    fun_prop
  have hallowed : IsOpen allowed := hopen.preimage hline.continuous
  have hzero : (0, 0) ∈ allowed := by simpa only [allowed, line, mem_preimage, zero_smul, add_zero] using hpoint
  have htransform : ContDiffOn ℝ ∞ transform allowed := by
    have hmaps : MapsTo line allowed domain := fun _ h => h
    have hf := hfunction.comp hline.contDiffOn hmaps
    have hh := hperturbation.comp hline.contDiffOn hmaps
    exact contDiffOn_fst.prodMk (hf.sub (contDiffOn_fst.mul hh))
  have hf := (hfunction point hpoint).contDiffAt (hopen.mem_nhds hpoint)
  have hh := (hperturbation point hpoint).contDiffAt (hopen.mem_nhds hpoint)
  have hlineDerivative : HasFDerivAt line
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight direction) (0, 0) := by
    simpa only [line] using (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const direction |>.const_add point
  have hfunctionLine : HasFDerivAt function (fderiv ℝ function point) (line (0, 0)) := by
    simpa only [line, zero_smul, add_zero] using (hf.differentiableAt (by simp)).hasFDerivAt
  have hperturbationLine : HasFDerivAt perturbation (fderiv ℝ perturbation point) (line (0, 0)) := by
    simpa only [line, zero_smul, add_zero] using (hh.differentiableAt (by simp)).hasFDerivAt
  have hfunctionDerivative := hfunctionLine.comp (0, 0) hlineDerivative
  have hperturbationDerivative := hperturbationLine.comp (0, 0) hlineDerivative
  let linear := levelCurveLinearEquiv (fderiv ℝ function point direction) (perturbation point) hregular
  have hderivative : HasFDerivAt transform (linear : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).prodMk
      (hfunctionDerivative.sub ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).mul hperturbationDerivative))
    change HasFDerivAt transform _ (0, 0) at h
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro pair
    apply Prod.ext
    · rfl
    · change fderiv ℝ function point (pair.2 • direction) -
          (0 * fderiv ℝ perturbation point (pair.2 • direction) +
            perturbation (point + (0 : ℝ) • direction) * pair.1) =
          -perturbation point * pair.1 + fderiv ℝ function point direction * pair.2
      simp only [map_smul, smul_eq_mul, zero_mul, zero_add, zero_smul, add_zero]
      ring
  obtain ⟨chart, hchartPoint, hchartAllowed, hchartFormula, hchartSmooth, hchartInverse⟩ :=
    exists_smooth_local_inverse hallowed htransform hzero linear hderivative
  have hbase : chart (0, 0) = (0, function point) := by
    rw [hchartFormula]
    simp only [transform, line, zero_smul, add_zero, zero_mul, sub_zero]
  have htarget : (0, function point) ∈ chart.target := by
    rw [← hbase]
    exact chart.map_source hchartPoint
  have hinverseZero : chart.symm (0, function point) = (0, 0) := by
    rw [← hbase, chart.left_inv hchartPoint]
  have hinverseSmooth := (hchartInverse _ htarget).contDiffAt (chart.open_target.mem_nhds htarget)
  have hchartDerivative : HasFDerivAt chart (linear : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (chart.symm (0, function point)) := by
    rw [hinverseZero, hchartFormula]
    exact hderivative
  have hinverseDerivative := chart.hasFDerivAt_symm htarget hchartDerivative
  let pairCurve : ℝ → ℝ × ℝ := fun parameter => chart.symm (parameter, function point)
  let curve : ℝ → E := fun parameter => point + (pairCurve parameter).2 • direction
  have hpairCurveSmooth : ContDiffAt ℝ ∞ pairCurve 0 :=
    hinverseSmooth.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hpairCurveDerivative := hinverseDerivative.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (function point)))
  have hheightDerivative : HasDerivAt (fun parameter => (pairCurve parameter).2)
      (linear.symm (1, 0)).2 0 := by
    simpa +instances only [pairCurve, Function.comp_apply, ContinuousLinearMap.coe_snd'] using!
      (hasFDerivAt_snd (𝕜 := ℝ) (p := pairCurve 0)).comp_hasDerivAt 0 hpairCurveDerivative
  have hcurveDerivative : HasDerivAt curve ((linear.symm (1, 0)).2 • direction) 0 :=
    (hheightDerivative.smul_const direction).const_add point
  refine ⟨curve, ?_, ?_, ?_, ?_⟩
  · simp only [curve, pairCurve, hinverseZero, zero_smul, add_zero]
  · exact contDiffAt_const.add (hpairCurveSmooth.snd.smul contDiffAt_const)
  · apply hcurveDerivative.congr_deriv
    change ((0 + perturbation point * 1) / fderiv ℝ function point direction) • direction = _
    rw [mul_one, zero_add]
  · have hpairTarget : ∀ᶠ parameter in 𝓝 (0 : ℝ), (parameter, function point) ∈ chart.target :=
      (continuousAt_id.prodMk continuousAt_const).eventually (chart.open_target.mem_nhds htarget)
    filter_upwards [hpairTarget] with parameter hparameter
    have hsource := chart.map_target hparameter
    have hallowedPoint := hchartAllowed hsource
    have hright := chart.right_inv hparameter
    rw [hchartFormula] at hright
    have hfirst := congrArg Prod.fst hright
    have hsecond := congrArg Prod.snd hright
    change (pairCurve parameter).1 = parameter at hfirst
    change function (curve parameter) - (pairCurve parameter).1 * perturbation (curve parameter) =
      function point at hsecond
    exact ⟨hallowedPoint, by rwa [hfirst] at hsecond⟩

end

end JSPPenrose
