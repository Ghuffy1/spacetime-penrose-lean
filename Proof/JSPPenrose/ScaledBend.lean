import JSPPenrose.BendExtension

/-! A vacuum bend on every sufficiently large scale, with fixed compact control of its first derivatives. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable {b : Boost} (W : BendWindow b) {x : E}

variable {m R : ℝ}

structure ScaledBend (b : Boost) (W : BendWindow b) (R : ℝ) (G K : Field) : Prop where
  regular : Regular G ∧ Regular K
  symmetric : Symmetric G ∧ Symmetric K
  positive : ∀ x : E, 4*R ≤ ‖x‖ → (toTensor G x).PosDef
  vacuum : ∀ x : E, 4*R ≤ ‖x‖ → margin G K x = 0
  inner : ∀ x : E, 4*R ≤ ‖x‖ → ‖x‖ < 6*R →
    toTensor G x = b.planeMetric x ∧ toTensor K x = b.planeK x
  outer : ∀ x : E, W.outer*R < ‖x‖ →
    toTensor G x = staticMetric b.m x ∧ toTensor K x = 0
  control : ∀ x : E, 4*R ≤ ‖x‖ → ‖x‖ ≤ (W.outer+2)*R →
    firstData R (toTensor G) (toTensor K) x ∈ W.values

theorem BendWindow.scaled_bend (hr : b.m ≤ R) : ∃ G K, ScaledBend b W R G K := by
  have hp := b.positive.trans_le hr
  have hm := div_pos b.positive hp
  have hu := (div_le_one hp).mpr hr
  have hh (z : E) (hz : 4*R ≤ ‖z‖) : 4 ≤ ‖R⁻¹ • z‖ := by
    rw [norm_undo hp]
    exact (le_div_iff₀ hp).mpr hz
  have hg := W.g_regular hm hu
  have hk := W.k_regular hm hu
  refine ⟨zoom R⁻¹ 1 (W.g (b.m/R)),zoom R⁻¹ R⁻¹ (W.k (b.m/R)),
    ⟨hg.zoomed _ _,hk.zoomed _ _⟩,⟨(W.g_symm _).zoomed _ _,(W.k_symm hm hu).zoomed _ _⟩,
    fun z hz => ?_,fun z hz => ?_,fun z hz hx => ?_,fun z hz => ?_,fun z hz hx => ?_⟩
  · rw [zoom_one]
    exact W.positive hm hu (hh z hz)
  · rw [zoom_margin hg hk (inv_pos.mpr hp),W.zero_margin hm hu (hh z hz),mul_zero]
  · have hy := hh z hz
    have ht : ‖R⁻¹ • z‖ < 6 := by rw [norm_undo hp]; exact (div_lt_iff₀ hp).mpr hx
    obtain ⟨ha,hd⟩ := W.start hm (by linarith : b.m/R < ‖R⁻¹ • z‖) ht
    rw [zoom_one,zoom_value,(W.g_germ _ hy).eq_of_nhds,(W.k_germ _ hy).eq_of_nhds,ha,hd]
    exact ⟨b.normalized_metric hp z,b.normalized_form hp z⟩
  · have ht : W.outer < ‖R⁻¹ • z‖ := by rw [norm_undo hp]; exact (lt_div_iff₀ hp).mpr hz
    have hy : 4 ≤ ‖R⁻¹ • z‖ := by linarith [W.large]
    obtain ⟨ha,hd⟩ := W.finish (b.m/R) ht
    rw [zoom_one,zoom_value,(W.g_germ _ hy).eq_of_nhds,(W.k_germ _ hy).eq_of_nhds,ha,hd,
      static_normalized _ hp,smul_zero]
    exact ⟨rfl,rfl⟩
  · rw [zoom_firstData hg hp]
    apply W.compact_member hm hu (hh z hz)
    rw [norm_undo hp]
    exact (div_le_iff₀ hp).mpr hx

end JSPPenrose.RestCorrection
