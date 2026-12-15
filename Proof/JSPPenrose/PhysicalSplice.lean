import JSPPenrose.DecayPair

/-! The annular splice in physical coordinates, before correction of the small energy loss. -/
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

variable {a σ : ℝ}

structure Splice (A G H L : Field) (r ε η : ℝ) (g k : Field) : Prop where
  regular : Regular g ∧ Regular k
  symmetric : Symmetric g ∧ Symmetric k
  inside : ∀ z : E, ‖z‖ ≤ r →
    toTensor g z = toTensor (restore A) z ∧ toTensor k z = toTensor H z
  outside : ∀ z : E, 4*r ≤ ‖z‖ →
    toTensor g z = toTensor (restore G) z ∧ toTensor k z = toTensor L z
  positive : ∀ z : E, r ≤ ‖z‖ → ‖z‖ ≤ 4*r → (toTensor g z).PosDef ∧
    ∀ v : E, (1-ε)*‖v‖^2 ≤ normForm (toTensor g z) v ∧
      normForm (toTensor g z) v ≤ (1+ε)*‖v‖^2
  deficit : ∀ z : E, r ≤ ‖z‖ → ‖z‖ ≤ 4*r →
    0 ≤ margin (restore A) H z → 0 ≤ margin (restore G) L z →
      -η ≤ r ^ 3 * margin g k z

theorem DecayPair.splice {τ : ℝ} (h : DecayPair A H σ) (g : DecayPair G L τ)
    (hm : Matched (A-G) (H-L)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∃ g k, Splice A G H L r ε η g k := by
  obtain ⟨r,a,_,ha,p⟩ := h.paired g hm
  obtain ⟨d⟩ := p.repair
  have ht := radii_tendsto r
  have hz := powerRate_zero ht (show 0 < a by linarith)
  have he := p.physical_positive d h.symm g.symm ht hz hε
  have hm' := p.physical_deficit d h.metric g.metric h.tensor g.tensor h.symm g.symm h.symmK
    g.symmK ht hz (powerRate_square ht ha) hη
  filter_upwards [he,hm',eventually_ge_atTop (r+1),ht.eventually (eventually_gt_atTop 0)]
    with t hp hd hrt hpos
  have eq : radii r t = t := max_eq_right hrt
  refine ⟨d.physicalMetric t,d.physicalTensor t, p.physical_regular d t,
    d.physical_symmetry t h.symm g.symm h.symmK g.symmK,?_,?_,?_,?_⟩
  · exact fun _ hx => d.agree_inner t hpos (eq.symm ▸ hx)
  · exact fun _ hx => d.agree_outer t hpos (eq.symm ▸ hx)
  · exact fun z h₁ h₂ => hp z (eq.symm ▸ h₁) (eq.symm ▸ h₂)
  · intro z h₁ h₂ hu hv
    have hq := hd z (eq.symm ▸ h₁) (eq.symm ▸ h₂) hu hv
    rwa [eq] at hq

end JSPPenrose.RestCorrection
