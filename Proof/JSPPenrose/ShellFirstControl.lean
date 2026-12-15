import JSPPenrose.ChargedSplice

/-! Uniform first-order control for subsequent radial deformations. -/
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

variable {T : Type*} {B : T → ℝ}

variable {R : T → ℝ} {A G H L : Field}

variable {l : Filter T}

variable (d : LinearRepair R B (A-G) (H-L))

def FirstClose (r ε : ℝ) (g k : Field) : Prop :=
  ∀ z : E, r ≤ ‖z‖ → ‖z‖ ≤ 4*r → matrixError (toTensor g z) < ε ∧
    ∀ i j, |r * k i j z| < ε ∧ ∀ a, |r * ∂ₑ a (g i j) z| < ε

theorem window_small {f : T → E → ℝ} (h : EstimateOn B window f)
    (hb : Tendsto B l (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in l, ∀ x ∈ window, |f t x| < ε := by
  have ht := (on_window (l := l) (u := f) h).trans_tendsto (hb.comp tendsto_fst)
  have hf : ∀ᶠ p : T × E in windowFilter l, |f p.1 p.2| < ε :=
    ht.abs.eventually (gt_mem_nhds (by simpa using he))
  exact eventually_prod_principal_iff.mp hf

theorem ScaledPair.first_close (p : ScaledPair R B A G H L) (hr : Tendsto R l atTop)
    (hb : Tendsto B l (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in l, FirstClose (R t) ε (d.physicalMetric t) (d.physicalTensor t) := by
  have hm := p.metric_bounds d
  have hk := p.tensor_bounds d
  have h₁ := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    window_small (hk i j).bound hb he
  have h₂ := eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun a =>
    window_small ((hm i j).part a).bound hb he
  filter_upwards [h₁,h₂,p.small_matrix d hr hb he,hr.eventually (eventually_gt_atTop 0)]
    with t ht hu hv hp
  intro z hz hw
  refine ⟨hv z hz hw,?_⟩
  intro i j
  have hx := scaled_position hp hz hw
  constructor
  · rw [LinearRepair.physicalTensor,zoom,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    exact ht i j _ hx
  · intro a
    unfold LinearRepair.physicalMetric zoom
    rw [part_zoom (restored_regular (hm.regular t) i j),one_mul,← mul_assoc,
      mul_inv_cancel₀ hp.ne',one_mul,restore_deriv (hm.regular t)]
    exact hu i j a _ hx

end JSPPenrose.RestCorrection
