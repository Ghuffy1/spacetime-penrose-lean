module

public import JSPPenrose.JangTensorGlobalBound
public import JSPPenrose.JangFluxMonotonicity

/-!
The slope dependence of the Jang tensor trace can be written as a
quadratic tensor evaluation on the bounded normalized graph flux.
It is globally Lipschitz in the gradient, uniformly on compact base sets.
-/

@[expose] public section

namespace JSPPenrose.Jang

noncomputable section

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem graphFlux_norm_le_one (gradient : V) : ‖graphFlux gradient‖ ≤ 1 := by
  have hweight := graphWeight_pos gradient
  have hnorm : ‖gradient‖ ≤ graphWeight gradient := by
    have hsquare := graphWeight_sq gradient
    nlinarith [norm_nonneg gradient]
  rw [graphFlux, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hweight)]
  have h := (div_le_one hweight).mpr hnorm
  simpa only [div_eq_mul_inv, mul_comm] using h

variable [FiniteDimensional ℝ V]

theorem graphTrace_flux_formula (tensor : V →L[ℝ] V →L[ℝ] ℝ) (gradient : V) :
    graphTrace tensor gradient = MetricContraction.trace tensor -
      tensor (graphFlux gradient) (graphFlux gradient) := by
  simp only [graphTrace, graphFlux, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    div_eq_mul_inv, inv_pow] <;> ring

theorem graphTrace_gradient_lipschitz (tensor : V →L[ℝ] V →L[ℝ] ℝ)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ first second, |tensor first second| ≤ bound * ‖first‖ * ‖second‖)
    (first second : V) :
    |graphTrace tensor first - graphTrace tensor second| ≤ 4 * bound * ‖first - second‖ := by
  let firstFlux := graphFlux first
  let secondFlux := graphFlux second
  have hfirst : ‖firstFlux‖ ≤ 1 := graphFlux_norm_le_one first
  have hsecond : ‖secondFlux‖ ≤ 1 := graphFlux_norm_le_one second
  have hflux : ‖firstFlux - secondFlux‖ ≤ 2 * ‖first - second‖ :=
    graphFlux_lipschitz.norm_sub_le first second
  have hsplit : tensor firstFlux firstFlux - tensor secondFlux secondFlux =
      tensor (firstFlux - secondFlux) firstFlux + tensor secondFlux (firstFlux - secondFlux) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply] <;> ring
  rw [graphTrace_flux_formula, graphTrace_flux_formula]
  change |(MetricContraction.trace tensor - tensor firstFlux firstFlux) -
    (MetricContraction.trace tensor - tensor secondFlux secondFlux)| ≤ _
  have habsolute : |(MetricContraction.trace tensor - tensor firstFlux firstFlux) -
      (MetricContraction.trace tensor - tensor secondFlux secondFlux)| =
      |tensor firstFlux firstFlux - tensor secondFlux secondFlux| := by
    rw [show (MetricContraction.trace tensor - tensor firstFlux firstFlux) -
      (MetricContraction.trace tensor - tensor secondFlux secondFlux) =
      -(tensor firstFlux firstFlux - tensor secondFlux secondFlux) by ring, abs_neg]
  rw [habsolute, hsplit]
  calc
    _ ≤ |tensor (firstFlux - secondFlux) firstFlux| + |tensor secondFlux (firstFlux - secondFlux)| := abs_add_le _ _
    _ ≤ bound * ‖firstFlux - secondFlux‖ * ‖firstFlux‖ +
        bound * ‖secondFlux‖ * ‖firstFlux - secondFlux‖ :=
      add_le_add (hbound _ _) (hbound _ _)
    _ ≤ bound * (2 * ‖first - second‖) * 1 +
        bound * 1 * (2 * ‖first - second‖) := by gcongr
    _ = 4 * bound * ‖first - second‖ := by ring

end

end JSPPenrose.Jang
