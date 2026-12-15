import JSPPenrose.RestCutoff
import JSPPenrose.ShellLinearEstimates

/-! Product formulas for both Euclidean constraint commutators, using at most one derivative of the starting metric in the scalar term and none of the extrinsic curvature in the vector term. -/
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

def trim (H : Field) (i j : I) (x : E) : ℝ := cut x * H i j x

def scalarTerm (i j : I) (f : E → ℝ) (x : E) : ℝ :=
  ∂ₑ i (∂ₑ j cut.fn) x * f x + ∂ₑ j cut.fn x * ∂ₑ i f x + ∂ₑ i cut.fn x * ∂ₑ j f x

def scalarCom (H : Field) (x : E) : ℝ :=
  ∑ i, ∑ j, scalarTerm i j (traceChange 1 H i j) x

def vectorCom (H : Field) (i : I) (x : E) : ℝ :=
  ∑ j, ∂ₑ j cut.fn x * traceChange 1 H i j x

theorem trim_trace (H : Field) : traceChange 1 (trim H) = trim (traceChange 1 H) := by
  funext i j x
  by_cases h : i = j <;> simp [traceChange,trim,h,traceFlat,← Finset.mul_sum,mul_sub]

theorem scalar_product {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i j : I) (x : E) :
    ∂ₑ i (∂ₑ j (fun z => cut z * f z)) x =
      cut x * ∂ₑ i (∂ₑ j f) x + scalarTerm i j f x := by
  have e : ∂ₑ j (fun z => cut z * f z) =
      fun z => ∂ₑ j cut.fn z * f z + cut z * ∂ₑ j f z :=
    funext (part_mul cut.smooth hf j)
  have h := smooth_partial cut.smooth j
  have k := smooth_partial hf j
  rw [e,part_add (h.mul hf) (cut.smooth.mul k),part_mul h hf,part_mul cut.smooth k]
  unfold scalarTerm
  ring

theorem linear_trim_scalar {H : Field} (h : Regular H) (x : E) :
    linearScalar (trim H) x = cut x * linearScalar H x + scalarCom H x := by
  rw [linearScalar,trim_trace,linearScalar,doubleDiv,doubleDiv,scalarCom]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    scalar_product (h.trace 1 i j) i j x

theorem linear_trim_vector {H : Field} (h : Regular H) (i : I) (x : E) :
    linearMomentum (trim H) i x = cut x * linearMomentum H i x + vectorCom H i x := by
  rw [linearMomentum,trim_trace,linearMomentum,vectorCom,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold trim
  rw [part_mul cut.smooth (h.trace 1 i j),add_comm]

end JSPPenrose.RestCorrection
