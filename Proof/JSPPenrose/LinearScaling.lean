import JSPPenrose.CutoffMoments

/-! Exact Euclidean scaling of both linearized constraint densities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

def zoom (R c : ℝ) (A : Field) (i j : I) (x : E) : ℝ := c * A i j (R • x)

def rescale (R : ℝ) (f : E → ℝ) (x : E) : ℝ := R^2 * f (R • x)

theorem part_zoom {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : I) (R c : ℝ) :
    ∂ₑ i (fun z => c * f (R • z)) = fun x => (c*R) * ∂ₑ i f (R • x) := by
  let L : E →L[ℝ] E := R • ContinuousLinearMap.id ℝ E
  funext x
  have ht : ContDiff ℝ ∞ (f ∘ L) := hf.comp L.contDiff
  change ∂ₑ i (fun z => c * (f ∘ L) z) x = (c*R) * ∂ₑ i f (L x)
  rw [part_const_mul ht,partialDerivative,fderiv_comp x (hf.differentiable (by simp) (L x))
    L.differentiableAt,ContinuousLinearMap.fderiv]
  change c * fderiv ℝ f (L x) (R • spatialDirection i) = _
  rw [map_smul,smul_eq_mul,partialDerivative,mul_assoc]

theorem Regular.zoomed {H : Field} (h : Regular H) (R c : ℝ) : Regular (zoom R c H) := by
  intro i j
  exact contDiff_const.mul ((h i j).comp
    (show ContDiff ℝ ∞ (fun z : E => R • z) by fun_prop))

theorem Symmetric.zoomed {H : Field} (h : Symmetric H) (R c : ℝ) :
    Symmetric (zoom R c H) := by
  intro i j
  funext x
  simp only [zoom,h i j]

theorem zoom_trace (H : Field) (R c : ℝ) :
    traceChange 1 (zoom R c H) = zoom R c (traceChange 1 H) := by
  funext i j x
  by_cases h : i = j <;> simp [traceChange,zoom,h,traceFlat,← Finset.mul_sum,mul_sub]

theorem zoom_scalar {H : Field} (h : Regular H) (R : ℝ) :
    linearScalar (zoom R 1 H) = rescale R (linearScalar H) := by
  funext x
  rw [linearScalar,zoom_trace,rescale,linearScalar,doubleDiv,doubleDiv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have ht := h.trace 1 i j
  unfold zoom
  rw [part_zoom ht, part_zoom (smooth_partial ht j),one_mul,pow_two]

theorem zoom_vector {H : Field} (h : Regular H) (R : ℝ) (i : I) :
    linearMomentum (zoom R R H) i = rescale R (linearMomentum H i) := by
  funext x
  rw [linearMomentum,zoom_trace,rescale,linearMomentum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold zoom
  rw [part_zoom (h.trace 1 i j),pow_two]

end JSPPenrose.RestCorrection
