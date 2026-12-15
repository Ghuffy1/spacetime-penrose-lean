import JSPPenrose.CompactStressFamily
import JSPPenrose.LinearScaling

/-! Linearity in component fields and linearity of the Euclidean constraints. -/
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

variable {A H : Field}

theorem Regular.plus (h : Regular A) (k : Regular H) : Regular (A + H) :=
  fun i j => (h i j).add (k i j)

theorem Regular.minus (h : Regular A) (k : Regular H) : Regular (A - H) :=
  fun i j => (h i j).sub (k i j)

theorem Symmetric.plus (h : Symmetric A) (k : Symmetric H) : Symmetric (A + H) := by
  intro i j
  simp only [Pi.add_apply,h i j,k i j]

theorem Symmetric.minus (h : Symmetric A) (k : Symmetric H) : Symmetric (A - H) := by
  intro i j
  simp only [Pi.sub_apply,h i j,k i j]

theorem trim_symmetric (h : Symmetric A) : Symmetric (trim A) := by
  intro i j
  funext x
  simp only [trim,h i j]

theorem trace_add (A H : Field) :
    traceChange 1 (A+H) = traceChange 1 A + traceChange 1 H := by
  funext i j x
  by_cases h : i = j <;> simp [traceChange,traceFlat,h,Finset.sum_add_distrib]
  ring

theorem linearScalar_add (h : Regular A) (k : Regular H) (x : E) :
    linearScalar (A+H) x = linearScalar A x + linearScalar H x := by
  rw [linearScalar,trace_add]
  exact doubleDiv_add (h.trace 1) (k.trace 1) x

theorem linearScalar_sub (h : Regular A) (k : Regular H) (x : E) :
    linearScalar (A-H) x = linearScalar A x - linearScalar H x := by
  have e := linearScalar_add (h.minus k) k x
  rw [sub_add_cancel] at e
  exact eq_sub_of_add_eq e.symm

theorem linearMomentum_add (h : Regular A) (k : Regular H) (i : I) (x : E) :
    linearMomentum (A+H) i x = linearMomentum A i x + linearMomentum H i x := by
  rw [linearMomentum,trace_add,linearMomentum,linearMomentum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => part_add (h.trace 1 i j) (k.trace 1 i j) j x

theorem linearMomentum_sub (h : Regular A) (k : Regular H) (i : I) (x : E) :
    linearMomentum (A-H) i x = linearMomentum A i x - linearMomentum H i x := by
  have e := linearMomentum_add (h.minus k) k i x
  rw [sub_add_cancel] at e
  exact eq_sub_of_add_eq e.symm

theorem zoom_sub (A H : Field) (R c : ℝ) :
    zoom R c (A-H) = zoom R c A - zoom R c H := by
  funext i j x
  simp [zoom,mul_sub]

end JSPPenrose.RestCorrection
