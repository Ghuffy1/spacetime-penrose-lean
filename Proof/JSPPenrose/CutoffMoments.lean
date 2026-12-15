import JSPPenrose.TrimmedParts

/-! The compact commutators tested on affine functions and Euclidean Killing fields. No parity or convergence of higher asymptotic charges is used. -/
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

variable {w : E → ℝ} {H : Field}

theorem regular_linearScalar (h : Regular H) : ContDiff ℝ ∞ (linearScalar H) := by
  unfold linearScalar doubleDiv
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    smooth_partial (smooth_partial (h.trace 1 i j) j) i

theorem regular_linearMomentum (h : Regular H) (i : I) :
    ContDiff ℝ ∞ (linearMomentum H i) :=
  ContDiff.sum fun j _ => smooth_partial (h.trace 1 i j) j

def test (w f : E → ℝ) : ℝ := ∫ x, w x * (cut x * f x)

theorem cut_test_integrable {f : E → ℝ} (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) :
    Integrable (fun x => w x * (cut x * f x)) :=
  weighted_test_integrable hw (cut.smooth.mul hf)
    (IsCompact.of_isClosed_subset cut.compact (isClosed_tsupport _)
      (tsupport_mul_subset_left (f := cut.fn) (g := f)))

theorem test_scalar (hw : ContDiff ℝ ∞ w) (h : Regular H) :
    (∫ x, w x * scalarCom H x) =
      (∑ i, ∑ j, ∫ x, ∂ₑ j (∂ₑ i w) x * trim (traceChange 1 H) i j x) -
        test w (linearScalar H) := by
  have he := trimmed_scalar_parts hw h
  simp_rw [linear_trim_scalar h, mul_add] at he
  rw [integral_add (cut_test_integrable hw (regular_linearScalar h))
    (weighted_test_integrable hw (scalarCom_smooth h) (scalarSource H h).compact)] at he
  exact eq_sub_of_add_eq' he

theorem test_vector (hw : ContDiff ℝ ∞ w) (h : Regular H) (i : I) :
    (∫ x, w x * vectorCom H i x) =
      (- ∑ j, ∫ x, ∂ₑ j w x * trim (traceChange 1 H) i j x) -
        test w (linearMomentum H i) := by
  have he := trimmed_vector_parts hw h i
  simp_rw [linear_trim_vector h, mul_add] at he
  rw [integral_add (cut_test_integrable hw (regular_linearMomentum h i))
    (weighted_test_integrable hw (vectorCom_smooth h i) (vectorSource H h i).compact)] at he
  exact eq_sub_of_add_eq' he

theorem scalarSource_total (h : Regular H) :
    (scalarSource H h).total = -test (fun _ => 1) (linearScalar H) := by
  have e (i : I) : ∂ₑ i (fun _ => (1:ℝ)) = fun _ => 0 := funext (partialDerivative_const i 1)
  simpa [Source.total,scalarSource,e] using test_scalar (w := fun _ => 1) contDiff_const h

theorem scalarSource_first (h : Regular H) (k : I) :
    (scalarSource H h).moment k = -test (fun x => x k) (linearScalar H) := by
  have e (i : I) : ∂ₑ i (fun x => x k) = fun _ => if i = k then 1 else 0 :=
    funext (partial_coord i k)
  simpa [Source.moment,scalarSource,e] using test_scalar (smooth_component k) h

theorem vectorSource_total (h : Regular H) (i : I) :
    (vectorSource H h i).total = -test (fun _ => 1) (linearMomentum H i) := by
  simpa [Source.total,vectorSource] using test_vector (w := fun _ => 1) contDiff_const h i

theorem vectorSource_first (h : Regular H) (i k : I) :
    (vectorSource H h i).moment k =
      -(∫ x, trim (traceChange 1 H) i k x) - test (fun x => x k) (linearMomentum H i) := by
  have he := test_vector (smooth_component k) h i
  have hv (j : I) : (∫ x, ∂ₑ j (fun z => z k) x * trim (traceChange 1 H) i j x) =
      if j = k then (∫ x, trim (traceChange 1 H) i j x) else 0 := by
    by_cases hj : j = k <;> simp [partial_coord,hj]
  simp_rw [hv] at he
  simpa [Source.moment,vectorSource] using he

theorem vectorSource_rotation (h : Regular H) (hy : Symmetric H) (i j : I) :
    rotation (vectorSource H h) i j =
      (test (fun x => x i) (linearMomentum H j) -
        test (fun x => x j) (linearMomentum H i))/2 := by
  have ht : trim (traceChange 1 H) i j = trim (traceChange 1 H) j i := by
    funext x
    rw [trim,trim,hy.trace 1 i j]
  rw [rotation,vectorSource_first,vectorSource_first,ht]
  ring

end JSPPenrose.RestCorrection
