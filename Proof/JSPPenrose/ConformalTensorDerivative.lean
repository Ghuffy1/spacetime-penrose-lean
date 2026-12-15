module

public import JSPPenrose.ConformalConnection

/-!
The covariant derivative of the conformally rescaled second fundamental
form. Both the scalar derivative and the change of connection are included.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem scalarSquare_derivative {function : M → ℝ} {point : M}
    (hsmooth : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (fun x => function x ^ 2) point direction =
      2 * function point * mvfderiv (I := 𝓡∂ 3) function point direction := by
  rw [show (fun x => function x ^ 2) = (fun x => function x * function x) by funext x; ring]
  rw [mvfderiv_fun_mul hsmooth hsmooth]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem conformal_secondFundamentalDerivative (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M)
    (direction first second : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).secondFundamentalDerivative point direction first second =
      factor point ^ 2 * data.secondFundamentalDerivative point direction first second -
        2 * factor point *
          (mvfderiv (I := 𝓡∂ 3) factor point direction * data.secondFundamentalForm point first second +
            mvfderiv (I := 𝓡∂ 3) factor point first * data.secondFundamentalForm point direction second +
            mvfderiv (I := 𝓡∂ 3) factor point second * data.secondFundamentalForm point first direction -
            data.metric.inner point direction first *
              data.secondFundamentalForm point (data.gradient factor point) second -
            data.metric.inner point direction second *
              data.secondFundamentalForm point first (data.gradient factor point)) := by
  have hfirst := mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint first
  have hsecond := mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint second
  have htensor := tensorEvaluation_mdifferentiableAt
    (data.tensor_smooth.mdifferentiableAt (by simp)) hfirst hsecond
  have hfactor := hsmooth.mdifferentiableAt (x := point) (by simp)
  have hpower : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => factor x ^ 2) point :=
    hfactor.pow 2
  simp only [secondFundamentalDerivative_eq_extend, tensorDerivativeOnFields,
    conformal_secondFundamentalForm]
  rw [mvfderiv_fun_mul hpower htensor]
  rw [data.conformal_connection_apply factor hsmooth hpositive hfirst,
    data.conformal_connection_apply factor hsmooth hpositive hsecond]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
    scalarSquare_derivative hfactor, extend_apply_self, map_add, map_sub, map_smul]
  field_simp [(hpositive point).ne']
  ring

end

end JSPPenrose.SmoothInitialData
