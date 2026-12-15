import JSPPenrose.SpatialBoost

/-! Divergence of a radial vector with an arbitrary scalar coefficient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


def radialVector (f : E → ℝ) (x : E) : CartesianPoint := fun i => f x * x i

theorem radial_smooth {f : E → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialVector f) :=
  contDiff_pi.mpr fun i => h.mul (smooth_component i)

theorem coordinate_partial (i j : I) (x : E) :
    ∂ₑ i (fun y : E => y j) x = (1:CovariantTensor) i j := by
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j) x (spatialDirection i) = _
  rw [ContinuousLinearMap.fderiv]
  simp [spatialDirection,Matrix.one_apply,eq_comm]

theorem radial_divergence {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) :
    spatialDivergence (radialVector f) x = fderiv ℝ f x x + 3 * f x := by
  have he : (∑ i, ∂ₑ i f x * x i) = fderiv ℝ f x x := by
    have ht := congrArg (fderiv ℝ f x) (direction_sum x)
    simpa [partialDerivative,map_sum,mul_comm] using ht
  rw [divergence_rows (radial_smooth hf)]
  unfold radialVector
  simp_rw [part_mul hf (smooth_component _),coordinate_partial]
  rw [Finset.sum_add_distrib,he]
  simp [SpatialIndex]

theorem radial_div_comp {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] E) (x : E) :
    spatialDivergence (radialVector (f ∘ L)) x =
      spatialDivergence (radialVector f) (L x) := by
  rw [radial_divergence (hf.comp L.contDiff),radial_divergence hf,
    fderiv_comp x (hf.differentiable (by simp) _) L.differentiableAt,L.fderiv]
  rfl

theorem radial_value (f : E → ℝ) (x : E) (hx : 0 < ‖x‖) :
    radialContraction (radialVector f) x = f x * ‖x‖ := by
  unfold radialContraction radialVector
  simp only [← mul_div_assoc,mul_assoc,← Finset.sum_div,← Finset.mul_sum,← norm_components]
  field_simp

end JSPPenrose.RestCorrection
