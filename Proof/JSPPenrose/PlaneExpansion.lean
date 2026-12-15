import JSPPenrose.PlaneDilation
import JSPPenrose.PlaneSmooth

/-! Expansion at spatial infinity with differentiated remainders of every finite order. -/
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


variable (b : Boost)

theorem SmoothProfile.freeze {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : ℝ → E → Y} (h : SmoothProfile P) : SmoothProfile (fun _ => P 0) := by
  intro x hx
  exact (h x hx).comp (f := fun z : ℝ × E => ((0:ℝ),z.2)) ((0:ℝ),x) (contDiffAt_const.prodMk contDiffAt_snd)

theorem Boost.metric_profile : EndProfile 1 (fun x => b.planeMetric x - 1) b.scaledMetric :=
  ⟨fun _ hx => b.scaled_metric_smooth hx le_rfl, 1,one_pos,fun _ ht x _ =>
    b.metric_scaling ht x⟩

theorem Boost.form_profile : EndProfile 2 b.planeK b.scaledK :=
  ⟨fun _ hx => b.scaled_form_smooth hx le_rfl (by simp), 1,one_pos,fun _ ht x _ =>
    b.form_scaling ht x⟩

theorem Boost.metric_lead_profile :
    EndProfile 1 (toTensor b.leadingMetric) (fun _ => b.scaledMetric 0) :=
  ⟨b.metric_profile.smooth.freeze,3,by norm_num,fun _ ht => b.leading_metric_scale ht⟩

theorem Boost.form_lead_profile :
    EndProfile 2 (toTensor b.leadingTensor) (fun _ => b.scaledK 0) :=
  ⟨b.form_profile.smooth.freeze,3,by norm_num,fun _ ht => b.leading_tensor_scale ht⟩

theorem Boost.plane_decay (n : ℕ) :
    TensorDecay n 1 (fun x => b.planeMetric x - 1) ∧ TensorDecay n 2 b.planeK := by
  constructor
  · simpa only [tensorDecay_iff_derivativeDecay,Nat.cast_one] using b.metric_profile.decay n
  · simpa only [tensorDecay_iff_derivativeDecay,Nat.cast_ofNat] using b.form_profile.decay n

theorem Boost.metric_remainder {r : ℝ} (hr : 0 < r) (n : ℕ) :
    TensorDecay n 2 (toTensor (offset r b.planeMetric - b.leadingMetric)) := by
  have h := (b.metric_profile.extended hr).difference b.metric_lead_profile
    (fun _ _ => rfl) n
  rw [show ((1:ℕ):ℝ) + 1 = 2 by norm_num] at h
  exact h

theorem Boost.form_remainder {r : ℝ} (hr : 0 < r) (n : ℕ) :
    TensorDecay n 3 (toTensor (extend r b.planeK - b.leadingTensor)) := by
  have h := (b.form_profile.extended hr).difference b.form_lead_profile
    (fun _ _ => rfl) n
  rw [show ((2:ℕ):ℝ) + 1 = 3 by norm_num] at h
  exact h

end JSPPenrose.RestCorrection
