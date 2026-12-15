import JSPPenrose.BrayHalfRollNormal

/-! The coefficient of the singular acceleration is negative at a strictly
negative mean curvature seam. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rounding
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {a b c d s t r u : ℝ}

open FixedProfileJet.ExhaustionData AMOuter AMOuter.FoldBox CollarCoordinates
open scoped Matrix.Norms.Elementwise
variable {G A : TensorField} {x y : SpatialPoint} {φ : ℝ → ℝ} {i j k : SpatialIndex}
local notation "e₀" => spatialDirection 0

open FixedProfileJet.Exterior Matrix

theorem time_trace (hG : (G x).PosDef) (hs : ∀ᶠ y in 𝓝 x, (G y).IsSymm)
    (h : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ 0 → G y 0 i = 0) :
    FixedProfileJet.tensorTrace (tangentMatrix (G x)⁻¹ axis 0) (coordinateHessian G time x)
      = fullNormalTrace (G x) (tensorPartialDerivative 0 G x) / 2 := by
  have hp : 0 < (G x)⁻¹ 0 0 := hG.inv.diag_pos
  have hi := hs.self_of_nhds.inv
  unfold FixedProfileJet.tensorTrace fullNormalTrace
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [axis_tangent,hi.apply 0 i,hi.apply 0 j]
  by_cases hx : i = 0
  · subst i
    field_simp [hp.ne']
    ring
  by_cases hy : j = 0
  · subst j
    rw [hi.apply 0 i,inv_mixed hG h.self_of_nhds hx]
    simp
  rw [time_hessian_leaf hG hs h hx hy,inv_mixed hG h.self_of_nhds hx]
  ring

theorem test_sign (hG : (G x).PosDef) (hs : ∀ᶠ y in 𝓝 x, (G y).IsSymm)
    (h : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ 0 → G y 0 i = 0)
    (hm : levelTest G A 0 time x < 0) :
    fullNormalTrace (G x) (tensorPartialDerivative 0 G x) < 0 := by
  rw [levelTest,time_grad,tangentialValue,zero_smul,time_trace hG hs h] at hm
  have hz : FixedProfileJet.tensorTrace (tangentMatrix (G x)⁻¹ axis 0) 0 = 0 := by
    simp [FixedProfileJet.tensorTrace]
  rw [hz,zero_add] at hm
  by_contra! hnn
  exact hm.not_ge (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (div_nonneg hnn zero_le_two))

theorem time_germ {F : SpatialPoint → ℝ} (hF : F =ᶠ[𝓝 x] time) (G A : TensorField) :
    levelTest G A 0 F x = levelTest G A 0 time x := by
  have hd : grad F x = grad time x := funext (partialDerivative_congr hF)
  have hh : coordinateHessian G F x = coordinateHessian G time x := by
    ext i j
    have he : partialDerivative j F =ᶠ[𝓝 x] partialDerivative j time :=
      hF.eventuallyEq_nhds.mono fun _ hy => partialDerivative_congr hy j
    simp only [coordinateHessian,partialDerivative_congr he,partialDerivative_congr hF]
  rw [levelTest,levelTest,hd,hh]
end JSPPenrose.BrayHalf.Rounding
