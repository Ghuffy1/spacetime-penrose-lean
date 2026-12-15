import JSPPenrose.RepairedEnergy

/-! Decay and ADM limits for all fields eventually equal to the corrected static model. -/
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

variable {s : ℝ} {g k : TensorField}


structure RepairedTail (g k : TensorField) (m R ε : ℝ) : Prop where
  radius : 0 < R
  mass : 0 < m
  amount : 0 < ε
  exact_tail : ∃ s : ℝ, ∀ z : E, s < ‖z‖ → g z = repairedMetric m R ε z ∧ k z = 0

theorem RepairedTail.energy (h : RepairedTail g k m R ε) :
    Tendsto (admEnergyFlux g) atTop (𝓝 (m+2*ε)) := by
  obtain ⟨u,hu⟩ := h.exact_tail
  exact repaired_energy (s := u) h.radius (by linarith [h.mass,h.amount]) fun z hz => (hu z hz).1

theorem RepairedTail.decay (h : RepairedTail g k m R ε) (n : ℕ) :
    TensorDecay n 1 (fun z => g z - 1) := by
  obtain ⟨u,hu⟩ := h.exact_tail
  exact tensorDecay_of_coordinate_tail_eq (radius := u)
    (fun z hz => congrArg (fun A : CovariantTensor => A-1) (hu z hz).1) (repaired_decay m R ε n)

theorem RepairedTail.form (h : RepairedTail g k m R ε) (n : ℕ) :
    TensorDecay n 2 k := by
  obtain ⟨u,hu⟩ := h.exact_tail
  let b := restBoost m h.mass
  refine tensorDecay_of_coordinate_tail_eq (radius := u) ?_ (b.plane_decay n).2
  intro z hz
  rw [(hu z hz).2]
  ext i j
  simp [Boost.planeK,Boost.planeTerms,show b.p = 0 from rfl,
    show b.time z = 0 from by simp [Boost.time,b,restBoost]]

end JSPPenrose.RestCorrection
