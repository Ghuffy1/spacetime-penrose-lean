import JSPPenrose.RepairStrict

/-! Data and the conformal gain with exact inner and outer formulas in the original asymptotic chart. -/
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


variable {B C t m R ε r : ℝ} {x : E}

variable {g k : TensorField}

variable {S : Set FirstData} {d : FirstData} {n : E}

variable {G K : Field} {δ η : ℝ}


structure ChartRepair (g k : TensorField) (m A R ε c : ℝ) (G K : Field) (u : E → ℝ) : Prop where
  regular : Regular G ∧ Regular K
  symmetric : Symmetric G ∧ Symmetric K
  positive : ∀ z : E, R/2 < ‖z‖ → (toTensor G z).PosDef
  comparison : ∀ z : E, R/2 < ‖z‖ → ∀ v, c * normForm (g z) v ≤ normForm (toTensor G z) v
  inner : ∀ z : E, R/2 < ‖z‖ → ‖z‖ ≤ R → toTensor G z = g z ∧ toTensor K z = k z
  outer : ∀ z : E, A*R ≤ ‖z‖ → toTensor G z = staticMetric m z ∧ toTensor K z = 0
  smooth : ContDiff ℝ ∞ u
  bounds : ∀ z, 1 ≤ u z ∧ u z ≤ 2
  constant : ∀ z : E, ‖z‖ ≤ 3*R/4 → u z = u 0
  tail : ∀ z : E, A*R ≤ ‖z‖ → u z = 1 + ε/(‖z‖+R)
  strict : ∀ z : E, R/2 < ‖z‖ → 0 < chartMargin g k z → 0 < repairSupply G K u z
  far : ∀ z : E, A*R ≤ ‖z‖ → ε*R/64 * ‖z‖^(-(4:ℝ)) ≤ repairSupply G K u z

set_option maxHeartbeats 1500000 in
theorem RepairParameters.finish (h : RepairParameters S B C δ) {c : ℝ}
    (hs : ControlledSplice g k m B R (ε*δ) c S G K) (hm : 0 < m) (hr : m ≤ R)
    (he : 0 < ε) (hu : repairValue (B+1) C R ε 0 ≤ 2) :
    ChartRepair g k m (B+2) R ε c G K (repairFactor (B+1) C R ε) := by
  have hp := hm.trans_le hr
  have hb : 0 ≤ B+1 := by linarith only [h.large]
  have hf (z : E) : repairFactor (B+1) C R ε z ≤ 2 :=
    (repairValue_bound _ _ (norm_nonneg z) hp he).trans hu
  refine ⟨hs.regular,hs.symmetric,hs.positive,hs.comparison,hs.inner,
    fun z hz => hs.outer z (by linarith only [hz,hp]),repairFactor_smooth _ _ _ hp,
    fun z => ⟨(repairValue_one C ‖z‖ hb hp he).le,hf z⟩,?_,?_,
    fun z hz hi => h.strict_supply hs.toBentSplice hm hr he hz (hf z) hi,
    fun z hz => h.far hs.toBentSplice hm hr he hz⟩
  · intro z hz
    rw [repairFactor_early _ _ _ hp hz,repairFactor,norm_zero]
  · intro z hz
    exact repairValue_late C ε hb hp (by linarith only [hz] : (B+1+1)*R ≤ ‖z‖)

end JSPPenrose.RestCorrection
