import JSPPenrose.SegmentDensity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Coordinate product, trace and mixed derivative rules used in the construction of the linear inverses. -/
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

variable {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)

include hf hg in
theorem part_add (i : I) (x : E) :
    ∂ₑ i (fun z => f z + g z) x = ∂ₑ i f x + ∂ₑ i g x := by
  unfold partialDerivative
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

include hf hg in
theorem part_sub (i : I) (x : E) :
    ∂ₑ i (fun z => f z - g z) x = ∂ₑ i f x - ∂ₑ i g x := by
  unfold partialDerivative
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

include hf hg in
theorem part_mul (i : I) (x : E) :
    ∂ₑ i (fun z => f z * g z) x = ∂ₑ i f x * g x + f x * ∂ₑ i g x := by
  unfold partialDerivative
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [mul_comm,add_comm]

include hf in
theorem part_const_mul (a : ℝ) (i : I) (x : E) :
    ∂ₑ i (fun z => a * f z) x = a * ∂ₑ i f x := by
  rw [part_mul contDiff_const hf,partialDerivative_const,zero_mul,zero_add]

theorem part_sum {α : Type*} {s : Finset α} {F : α → E → ℝ}
    (h : ∀ j, ContDiff ℝ ∞ (F j)) (i : I) (x : E) :
    ∂ₑ i (fun z => ∑ j ∈ s, F j z) x = ∑ j ∈ s, ∂ₑ i (F j) x := by
  unfold partialDerivative
  rw [fderiv_fun_sum (fun j _ => (h j).differentiable (by simp) x),sum_apply]

include hf in
theorem part_pair (i j : I) (x : E) :
    ∂ₑ i (∂ₑ j f) x = fderiv ℝ (fderiv ℝ f) x (spatialDirection i) (spatialDirection j) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold partialDerivative
  rw [fderiv_clm_apply (hd.differentiable (by simp) x)
    (differentiableAt_const (spatialDirection j))]
  simp

include hf in
theorem part_symm (i j : I) (x : E) : ∂ₑ i (∂ₑ j f) x = ∂ₑ j (∂ₑ i f) x := by
  rw [part_pair hf,part_pair hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

end JSPPenrose.RestCorrection
