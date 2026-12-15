import JSPPenrose.ShellFirstControl

/-! Choosing a single splice with first derivative, definiteness and energy bounds. -/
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

variable {A H : Field} {σ : ℝ}
variable {G L : Field} {m : ℝ} {p : E}

theorem Charged.strong_splice (c₁ : Charged A H m p) (c₂ : Charged G L m p)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∃ g k, FirstClose r ε g k ∧ Splice A G H L r ε η g k := by
  obtain ⟨_,h⟩ := c₁.flat
  obtain ⟨_,g⟩ := c₂.flat
  have hm := c₁.matching c₂
  obtain ⟨r,a,_,ha,p⟩ := h.paired g hm
  obtain ⟨d⟩ := p.repair
  have ht := radii_tendsto r
  have hz := powerRate_zero ht (show 0 < a by linarith)
  have he := p.physical_positive d h.symm g.symm ht hz hε
  have hm' := p.physical_deficit d h.metric g.metric h.tensor g.tensor h.symm g.symm h.symmK
    g.symmK ht hz (powerRate_square ht ha) hη
  filter_upwards [p.first_close d ht hz hε,he,hm',eventually_ge_atTop (r+1),ht.eventually (eventually_gt_atTop 0)]
    with t hc hp hd hrt hpos
  have eq : radii r t = t := max_eq_right hrt
  refine ⟨d.physicalMetric t,d.physicalTensor t,?_, p.physical_regular d t,
    d.physical_symmetry t h.symm g.symm h.symmK g.symmK,?_,?_,?_,?_⟩
  · unfold FirstClose at hc ⊢
    intro z h₁ h₂
    have hu := hc z (eq.symm ▸ h₁) (eq.symm ▸ h₂)
    rwa [eq] at hu
  · exact fun _ hx => d.agree_inner t hpos (eq.symm ▸ hx)
  · exact fun _ hx => d.agree_outer t hpos (eq.symm ▸ hx)
  · exact fun z h₁ h₂ => hp z (eq.symm ▸ h₁) (eq.symm ▸ h₂)
  · intro z h₁ h₂ hu hv
    have hq := hd z (eq.symm ▸ h₁) (eq.symm ▸ h₂) hu hv
    rwa [eq] at hq

end JSPPenrose.RestCorrection
