import JSPPenrose.CutoffCommutator

/-! The cutoff commutators have one derivative at the original scale. No derivative of either constraint density occurs. -/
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

variable {T : Type*} {B : T → ℝ}

variable {A : T → Field}

theorem scalarTerm_jet {u : T → E → ℝ} (h : ShellJet B band 2 u) (i j : I) :
    Jet B 1 (fun r => scalarTerm i j (u r)) := by
  have hj := smooth_partial cut.smooth j
  have hc (k : I) : HasCompactSupport (∂ₑ k cut.fn) :=
    cut.compact.fderiv_apply ℝ (spatialDirection k)
  have h₁ := h.prev.test (smooth_partial hj i)
    ((hc j).fderiv_apply ℝ (spatialDirection i))
    ((partial_support _ i).trans (cut_derivative_support j))
  have h₂ := (h.part i).test hj (hc j) (cut_derivative_support j)
  have h₃ := (h.part j).test (smooth_partial cut.smooth i) (hc i) (cut_derivative_support i)
  exact (h₁.add h₂).add h₃

theorem scalarCom_jet (h : ShellField B band 2 A) :
    Jet B 1 (fun r => scalarCom (A r)) :=
  Jet.sum (s := Finset.univ) fun i =>
    Jet.sum (s := Finset.univ) fun j => scalarTerm_jet (h.trace i j) i j

theorem vectorCom_jet (h : ShellField B band 1 A) (i : I) :
    Jet B 1 (fun r => vectorCom (A r) i) :=
  Jet.sum (s := Finset.univ) fun j => (h.trace i j).test (smooth_partial cut.smooth j)
    (cut.compact.fderiv_apply ℝ (spatialDirection j)) (cut_derivative_support j)

end JSPPenrose.RestCorrection
