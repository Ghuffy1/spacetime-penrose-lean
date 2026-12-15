import JSPPenrose.ADMEnergyExistence
import JSPPenrose.SphereDecay
import JSPPenrose.ExteriorEquations

/-! First derivatives suffice to bound the curvature remainder and the difference between curvature and energy fluxes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise


open MeasureTheory Bornology

structure FirstOrderEnd (g : TensorField) (q a : ℝ) : Prop where
  rate : 1/2 < q
  radius : 0 < a
  decay : TensorDecay 1 q (fun x => g x - 1)
  symmetric : ∀ x i j, g x i j = g x j i
  smooth : ∀ x : SpatialPoint, a < ‖x‖ → ContDiffAt ℝ (⊤:ℕ∞) g x
  invertible : ∀ x : SpatialPoint, a < ‖x‖ → (g x).det ≠ 0

variable {g : TensorField} {q a : ℝ}

theorem FirstOrderEnd.asymptotic (h : FirstOrderEnd g q a) :
    Tendsto g (cocompact SpatialPoint) (𝓝 1) := by
  simpa only [sub_add_cancel,zero_add] using
    (h.decay.tendsto_zero (by linarith [h.rate])).add_const (1:CovariantTensor)

theorem FirstOrderEnd.uniform_inverse (h : FirstOrderEnd g q a) :
    ∀ᶠ x in cocompact SpatialPoint, ‖(g x)⁻¹‖ < 2 := by
  have hs : ContinuousAt (Ring.inverse : ℝ → ℝ) ((1 : CovariantTensor).det) := by
    have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [Matrix.det_one, heq]
    exact continuousAt_inv₀ one_ne_zero
  have ht := (continuousAt_matrix_inv (1 : CovariantTensor) hs).tendsto.comp h.asymptotic
  apply ht.norm.eventually_lt_const
  rw [inv_one]
  refine lt_of_le_of_lt ?_ (by norm_num : (1:ℝ) < 2)
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

theorem FirstOrderEnd.remainder_bound (h : FirstOrderEnd g q a) {x : SpatialPoint}
    (hx : a < ‖x‖) (hi : ‖(g x)⁻¹‖ ≤ 2) :
    ‖scalarCurvatureQuadraticRemainder g x‖ ≤ 378 * (36 * ‖fderiv ℝ g x‖)^2 := by
  have hc := h.smooth x hx
  have hd := hc.differentiableAt (by simp)
  refine norm_scalarCurvatureQuadraticRemainder_le (by positivity) hi ?_ ?_
  · intro i
    calc
      _ ≤ 9 * ‖(g x)⁻¹‖^2 * ‖tensorPartialDerivative i g x‖ :=
        norm_tensorPartialDerivative_inverse_le hc (h.invertible x hx) i
      _ ≤ 9 * 2^2 * ‖fderiv ℝ g x‖ := by
        gcongr
        exact tensorPartialDerivative_norm_le hd i
      _ = _ := by ring
  intro i j k
  calc
    _ ≤ (9/2:ℝ) * ‖(g x)⁻¹‖ * ‖fderiv ℝ g x‖ := norm_coordinateChristoffel_le hd i j k
    _ ≤ (9/2:ℝ) * 2 * ‖fderiv ℝ g x‖ := by gcongr
    _ ≤ _ := by gcongr; norm_num

theorem FirstOrderEnd.flux_bound (h : FirstOrderEnd g q a) {x : SpatialPoint}
    (hx : a < ‖x‖) (hi : ‖(g x)⁻¹‖ ≤ 2) :
    ‖scalarCurvatureFluxIntegrand g x - energyFluxIntegrand g x‖ ≤
      3 * (243 * (3 * 2 * ‖g x-1‖) * ‖fderiv ℝ g x‖) := by
  apply norm_scalarCurvatureFluxIntegrand_sub_energyFluxIntegrand_le (h.radius.trans hx)
  intro i
  have hv := norm_inverse_sub_one_le (g x) (h.invertible x hx)
  apply (norm_scalarCurvatureFluxVector_sub_energyFluxVector_le
    ((h.smooth x hx).differentiableAt (by simp)) h.symmetric hi i).trans
  have h1 : ‖(g x)⁻¹ - 1‖ ≤ 3 * 2 * ‖g x-1‖ := hv.trans (by gcongr)
  gcongr

end JSPPenrose.FixedProfileJet.Exterior
