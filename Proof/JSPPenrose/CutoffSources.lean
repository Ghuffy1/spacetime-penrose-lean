import JSPPenrose.CutoffCommutator

/-! Compact test functions representing the linearized errors. Both supports stay in the fixed transition band. -/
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

theorem scalarCom_support (H : Field) : tsupport (scalarCom H) ⊆ band := by
  refine closure_minimal ?_ compact_band.isClosed
  intro x hx
  by_contra he
  have h (i : I) : ∂ₑ i cut.fn x = 0 := by
    by_contra hn
    exact he (cut_derivative_support i (subset_tsupport _ hn))
  have h' (i j : I) : ∂ₑ i (∂ₑ j cut.fn) x = 0 := by
    by_contra hn
    exact he (cut_derivative_support j (partial_support _ i (subset_tsupport _ hn)))
  exact hx (by simp [scalarCom,scalarTerm,h,h'])

theorem vectorCom_support (H : Field) (i : I) : tsupport (vectorCom H i) ⊆ band := by
  refine closure_minimal ?_ compact_band.isClosed
  intro x hx
  by_contra he
  have h (j : I) : ∂ₑ j cut.fn x = 0 := by
    by_contra hn
    exact he (cut_derivative_support j (subset_tsupport _ hn))
  exact hx (by simp [vectorCom,h])

theorem scalarCom_smooth {H : Field} (h : Regular H) :
    ContDiff ℝ ∞ (scalarCom H) := by
  unfold scalarCom
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have hf := h.trace 1 i j
  have hd := smooth_partial cut.smooth
  exact (((smooth_partial (hd j) i).mul hf).add
    ((hd j).mul (smooth_partial hf i))).add ((hd i).mul (smooth_partial hf j))

theorem vectorCom_smooth {H : Field} (h : Regular H) (i : I) :
    ContDiff ℝ ∞ (vectorCom H i) :=
  ContDiff.sum fun j _ => (smooth_partial cut.smooth j).mul (h.trace 1 i j)

def scalarSource (H : Field) (h : Regular H) : Source where
  fn := scalarCom H
  smooth := scalarCom_smooth h
  compact := compact_band.of_isClosed_subset (isClosed_tsupport _) (scalarCom_support H)

def vectorSource (H : Field) (h : Regular H) (i : I) : Source where
  fn := vectorCom H i
  smooth := vectorCom_smooth h i
  compact := compact_band.of_isClosed_subset (isClosed_tsupport _) (vectorCom_support H i)

end JSPPenrose.RestCorrection
