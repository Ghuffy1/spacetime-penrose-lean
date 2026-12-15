import JSPPenrose.FluxRemainders

/-! The charge of any end with the prescribed boosted leading expansion. -/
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


variable {A G H L : Field}

structure BoostExpansion (b : Boost) (A H : Field) : Prop where
  base : DecayPair A H 1
  metric : TensorDecay 1 2 (toTensor (A-b.leadingMetric))
  form : TensorDecay 0 3 (toTensor (H-b.leadingTensor))

variable {b : Boost}

theorem energy_continuous (h : Regular A) :
    ContinuousOn (energyFluxIntegrand (toTensor A)) {x : E | (0:ℝ) < ‖x‖} := by
  rw [← radial_scalarRows h]
  exact radial_continuous (scalarRows_smooth h).continuous

theorem BoostExpansion.energy (h : BoostExpansion b A H) :
    Tendsto (admEnergyFlux (toTensor (restore A))) atTop (𝓝 (b.m*b.γ)) := by
  have ht := b.energy_leading_limit.perturb (energy_continuous b.leading_metric_regular)
    (energy_continuous (restored_regular h.base.metric)) (by norm_num : (2:ℝ)<3)
    (flat_energy_error h.base.metric b.leading_metric_regular h.metric)
  unfold FluxLimit at ht
  have hn : 16 * Real.pi ≠ 0 := by positivity
  have hu := ht.div_const (16*Real.pi)
  rw [mul_div_cancel_right₀ _ hn] at hu
  exact hu

theorem BoostExpansion.momentum (h : BoostExpansion b A H) (i : I) :
    Tendsto (admMomentumFlux (toTensor (restore A)) (toTensor H) i) atTop (𝓝 (b.m*b.p i)) := by
  obtain ⟨r,hr,hc⟩ := h.base.radial_continuous i
  have hf := flux_row_continuous h.base.tensor i hr
  have ht := (b.momentum_leading_limit i).perturb
    (flux_row_continuous b.leading_tensor_regular i hr) hf (by norm_num : (2:ℝ)<3)
    (flat_momentum_error h.base.tensor b.leading_tensor_regular h.form i)
  have hv := ht.perturb hf hc (by norm_num : (2:ℝ)<1+1+1) (h.base.flux_tail i)
  unfold FluxLimit at hv
  have hn : 8 * Real.pi ≠ 0 := by positivity
  have hu := hv.div_const (8*Real.pi)
  rw [mul_div_cancel_right₀ _ hn] at hu
  exact hu

def BoostExpansion.charges (h : BoostExpansion b A H) :
    ADMCharges (toTensor (restore A)) (toTensor H) where
  energy := b.m * b.γ
  momentum := b.m • b.p
  energy_limit := h.energy
  momentum_limit := h.momentum

theorem BoostExpansion.mass (h : BoostExpansion b A H) : h.charges.mass = b.m := by
  change Real.sqrt ((b.m * b.γ)^2 - ‖b.m • b.p‖^2) = b.m
  rw [norm_smul,Real.norm_of_nonneg b.positive.le,mul_pow,mul_pow,b.shell]
  rw [show b.m^2 * (1 + ‖b.p‖^2) - b.m^2 * ‖b.p‖^2 = b.m^2 by ring]
  exact Real.sqrt_sq b.positive.le

end JSPPenrose.RestCorrection
