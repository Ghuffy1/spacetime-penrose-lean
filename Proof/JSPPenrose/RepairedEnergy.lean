import JSPPenrose.RepairedProfile

/-! The repaired metric has precise ADM energy with a freely prescribable positive increment. -/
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


theorem repaired_metric_smooth (m ε : ℝ) (hr : 0 < R) (hx : 0 < ‖x‖) :
    ContDiffAt ℝ ∞ (repairedMetric m R ε) x := by
  have hn : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) x := contDiffAt_norm ℝ (norm_pos_iff.mp hx)
  have hs : ContDiffAt ℝ ∞ (staticMetric m) x :=
    ((contDiffAt_const.add (contDiffAt_const.mul (hn.inv hx.ne'))).pow 4).smul contDiffAt_const
  exact ((contDiffAt_const.add (contDiffAt_const.div (hn.add contDiffAt_const)
    (by change ‖x‖ + R ≠ 0; positivity))).pow 4).smul hs

theorem repaired_extended_energy (m ε : ℝ) (hr : 0 < R) (hm : 0 < m+2*ε) :
    Tendsto (admEnergyFlux (toTensor (restore (offset 1 (repairedMetric m R ε)))))
      atTop (𝓝 (m+2*ε)) := by
  let b := restBoost (m+2*ε) hm
  have hg : Regular (offset 1 (repairedMetric m R ε)) :=
    extend_regular one_pos fun z hz => (repaired_metric_smooth m ε hr (one_pos.trans hz)).sub
      contDiffAt_const
  have h := ((repaired_profile m R ε).extended one_pos).difference b.metric_lead_profile
    (fun z _ => repaired_leading m R ε hm z) 1
  rw [show ((1:ℕ):ℝ) + 1 = 2 by norm_num] at h
  have he := b.energy_leading_limit.perturb (energy_continuous b.leading_metric_regular)
    (energy_continuous (restored_regular hg)) (by norm_num : (2:ℝ)<3)
    (flat_energy_error hg b.leading_metric_regular h)
  unfold FluxLimit at he
  have hu := he.div_const (16*Real.pi)
  rw [mul_div_cancel_right₀ _ (by positivity : 16*Real.pi ≠ 0),
    show b.γ = 1 from rfl,mul_one] at hu
  exact hu

theorem repaired_energy (hr : 0 < R) (hm : 0 < m+2*ε)
    (hg : ∀ z : E, s < ‖z‖ → g z = repairedMetric m R ε z) :
    Tendsto (admEnergyFlux g) atTop (𝓝 (m+2*ε)) := by
  apply (repaired_extended_energy m ε hr hm).congr'
  have hu : ∀ z : E, max 3 s < ‖z‖ →
      g z = toTensor (restore (offset 1 (repairedMetric m R ε))) z := by
    intro z hz
    rw [hg z ((le_max_right _ _).trans_lt hz)]
    exact (extend_metric one_pos _ z (by linarith [le_max_left (3:ℝ) s])).symm
  filter_upwards [eventually_gt_atTop (max 3 s)] with v hv
  exact (admFluxes_eq_on_coordinate_tail _ hu
    (fun z _ => (rfl : zeroTensorField z = zeroTensorField z))
    (by linarith [le_max_left (3:ℝ) s]) hv).1.symm

end JSPPenrose.RestCorrection
