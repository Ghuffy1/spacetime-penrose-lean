import JSPPenrose.ZoomDecayWindows

/-! One family of radii for two inputs with possibly different decay rates. -/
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

structure DecayPair (A H : Field) (σ : ℝ) : Prop where
  metric : Regular A
  tensor : Regular H
  symm : Symmetric A
  symmK : Symmetric H
  rate : 1/2 < σ
  decay : TensorDecay 2 σ (toTensor A)
  decayK : TensorDecay 1 (σ+1) (toTensor H)

def radii (r t : ℝ) := max (r + 1) t

theorem radii_above (r t : ℝ) : r < radii r t :=
  (lt_add_one r).trans_le (le_max_left _ _)

theorem radii_tendsto (r : ℝ) : Tendsto (radii r) atTop atTop :=
  tendsto_atTop_mono (fun t => le_max_right (r+1) t) tendsto_id

theorem powerRate_zero {l : Filter T} (hr : Tendsto R l atTop) (ha : 0 < a) :
    Tendsto (powerRate R a) l (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp hr

theorem powerRate_square {l : Filter T} (hr : Tendsto R l atTop) (ha : 1/2 < a) :
    Tendsto (fun t => R t * sqScale (powerRate R a) t) l (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (show 0 < a+a-1 by linarith)).comp hr).congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  change R t ^ (-(a+a-1)) = R t * (R t ^ (-a) * R t ^ (-a))
  rw [show -(a+a-1) = 1+(-a + -a) by ring,Real.rpow_add ht,Real.rpow_one,Real.rpow_add ht]

theorem DecayPair.windows (h : DecayPair A H σ) (ha : 1/2 < a) (hσ : a ≤ σ) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ {U : Type} (ρ : U → ℝ), (∀ t, r < ρ t) →
      ShellField (powerRate ρ a) window 2 (fun t => zoom (ρ t) 1 A) ∧
      ShellField (powerRate ρ a) window 1 (fun t => zoom (ρ t) (ρ t) H) := by
  obtain ⟨r,hr,hf⟩ := metric_windows h.metric h.decay (by linarith) hσ
  obtain ⟨s,_,hg⟩ := tensor_windows h.tensor h.decayK (by linarith) hσ
  exact ⟨max r s,hr.trans (le_max_left _ _),fun ρ hρ =>
    ⟨hf ρ (fun t => (le_max_left _ _).trans_lt (hρ t)),
     hg ρ (fun t => (le_max_right _ _).trans_lt (hρ t))⟩⟩

theorem DecayPair.paired {τ : ℝ} (h : DecayPair A H σ) (g : DecayPair G L τ)
    (hm : Matched (A-G) (H-L)) :
    ∃ r a : ℝ, 1 ≤ r ∧ 1/2 < a ∧
      ScaledPair (radii r) (powerRate (radii r) a) A G H L := by
  let s := min σ τ
  have hs : 1/2 < s := lt_min h.rate g.rate
  obtain ⟨r,hr,hu⟩ := h.windows hs (min_le_left _ _)
  obtain ⟨u,_,hv⟩ := g.windows hs (min_le_right _ _)
  let ρ := radii (max r u)
  obtain ⟨hA,hH⟩ := hu ρ (fun t => (le_max_left _ _).trans_lt (radii_above _ t))
  obtain ⟨hG,hL⟩ := hv ρ (fun t => (le_max_right _ _).trans_lt (radii_above _ t))
  exact ⟨max r u,s,hr.trans (le_max_left _ _),hs,hG,hA,hL,hH,hm⟩

end JSPPenrose.RestCorrection
