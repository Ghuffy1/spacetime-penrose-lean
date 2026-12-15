import JSPPenrose.AMOuterMinIntegration

/-! Pass from the pointwise graph calibration to a fidelity estimate on the inner compact set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

structure Window (D : SmoothInitialData M) (S K : Set M) (ψ : M → ℝ) (C : ℝ) : Prop where
  ambient : ∃ c : SmoothCoordinateChart M, S ⊆ c.chart.source ∧
    c.chart.source ⊆ (𝓡∂ 3).interior M
  compact : IsCompact S
  core : K ⊆ S
  compactCore : IsCompact K
  unit : SmoothUnit ψ
  support : tsupport ψ ⊆ S
  one : ∀ p ∈ K, ψ p = 1
  bound : ∀ p ∈ S, speed D ψ p ≤ C

structure Trial (D : SmoothInitialData M) (S : Set M) (ψ a b u : M → ℝ)
    (δ L α β m ν B : ℝ) : Prop where
  aUnit : SmoothUnit a
  bUnit : SmoothUnit b
  smooth : C∞ u
  small : 0 < δ
  large : 0 < L
  scale : 0 < α
  error : 0 < β
  cap : 0 < m
  visc : 0 ≤ ν
  cap_le : m ≤ α * β
  trans : ∀ t, |deriv Real.smoothTransition t| ≤ B
  weight : ∀ p ∈ S, ν*D.jangWeight u p^3 ≤ 1/4
  equation : ∀ p ∈ S, Equation D (force D δ L a b ψ) u m ν p

theorem Trial.compare (h : Trial D S ψ a b u δ L α β m ν B)
    (hw : Window D S K ψ C) (hE : MeasurableSet E) (hf : SmoothUnit f) (hc : Compare D f ε) :
    2*δ*errorL1 D E K (ramp α ∘ u) ≤
      (β+B*α+2/L)*D.volume.real S +
      penalty δ L C * errorL1 D E S f + (6*δ)*errorL1 D E S a +
      (6*L*C ^ 2)*errorL1 D E S b + ε := by
  obtain ⟨c,hs,hi⟩ := hw.ambient
  let v := ramp α ∘ u
  have hv : SmoothUnit v := ramp_admissible _ h.smooth
  have hgreen := green_integral D ν hi hs hw.compact h.smooth (fitted_smooth hw.unit hv hf)
    ((fitted_support _ _ _).trans hw.support)
  have hv₁ := integrable_residual D hw.compact hE hv hw.unit
  have hv₂ := integrable_cost D hw.compact hw.unit hv
  have hv₃ := integrable_discrepancy D hw.compact hw.unit hv hf
  have hf₁ := integrable_cost D hw.compact hw.unit hf
  have hf₂ := integrable_miss D hw.compact hE hf
  have ha := integrable_miss D hw.compact hE h.aUnit
  have hb := integrable_miss D hw.compact hE h.bUnit
  have ht : IntegrableOn (fun _ => β+B*α+2/L) S D.volume :=
    integrableOn_const (D.volume_compact_lt_top hw.compact).ne
  have hv' := hv₁.const_mul (2*δ)
  have hf' := hf₂.const_mul (penalty δ L C)
  have ha' := ha.const_mul (6*δ)
  have hb' := hb.const_mul (6*L*C ^ 2)
  have h₁ := setIntegral_mono_on ((hv'.add hv₂).add hv₃)
    (((((hgreen.1.add hf₁).add ht).add hf').add ha').add hb') hw.compact.measurableSet
      (fun p hp => calibration E hw.unit h.smooth hf h.scale h.trans h.cap h.error h.cap_le h.visc
        (h.weight p hp) h.small h.large h.aUnit h.bUnit (hw.bound p hp) (h.equation p hp))
  rw [integral_add' (hv'.add hv₂) hv₃,integral_add' hv' hv₂,
    integral_add' ((((hgreen.1.add hf₁).add ht).add hf').add ha') hb',
    integral_add' (((hgreen.1.add hf₁).add ht).add hf') ha',
    integral_add' ((hgreen.1.add hf₁).add ht) hf',integral_add' (hgreen.1.add hf₁) ht,
    integral_add' hgreen.1 hf₁,hgreen.2,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_const_mul,setIntegral_const,smul_eq_mul] at h₁
  have h₂ := compare_restrict hc hi hs hw.compact hw.unit hw.support hv
  have h₃ := errorL1_core D hw.compact hE hv hw.unit hw.core hw.one hw.compactCore.measurableSet
  change 2*δ*errorL1 D E K v ≤ _
  unfold errorL1 at *
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (mul_nonneg zero_le_two h.small.le)]

theorem Trial.estimate (h : Trial D S ψ a b u δ L α β m ν B)
    (hw : Window D S K ψ C) (hE : Optimal D E) :
    2*δ*errorL1 D E K (ramp α ∘ u) ≤
      (β+B*α+2/L)*D.volume.real S + (6*δ)*errorL1 D E S a +
      (6*L*C ^ 2)*errorL1 D E S b := by
  obtain ⟨he,f,ε,hf,hL,hε,hc⟩ := hE
  have ht : Tendsto (fun i => errorL1 D E S (f i)) atTop (𝓝 0) := hL S hw.compact
  have hv := tendsto_const_nhds (x:=(β+B*α+2/L)*D.volume.real S)
    (f:=atTop (α:=ℕ))
  have hr := (((hv.add (ht.const_mul (penalty δ L C))).add_const
    ((6*δ)*errorL1 D E S a)).add_const ((6*L*C ^ 2)*errorL1 D E S b)).add hε
  simpa only [mul_zero,add_zero] using
    ge_of_tendsto' hr (fun i => h.compare hw he (hf i) (hc i))

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
