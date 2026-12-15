import JSPPenrose.BrayHalfGain

/-! A scalar Green identity compares the defect of any transition with
the integral of the mean curvature of an exterior test. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


theorem gain_compact (D : SmoothInitialData M) (F : M → ℝ)
    (hc : HasCompactSupport θ) : HasCompactSupport (gain D F θ) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (gain_zero D F hn)

theorem gain_integrable (D : SmoothInitialData M)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F)
    (hθ : Cutoff Ω θ) (hr : regularOn F θ) (hf : Transition Ω f) :
    Integrable (fun x => (1-f x) * gain D F θ x) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  refine ((continuous_const.sub hf.smooth.continuous).mul
    (gain_continuous D hF hθ.smooth hr)).integrable_of_hasCompactSupport
      (compact_defect hf (fun x hx => gain_zero D F ?_))
  exact notMem_tsupport_iff_eventuallyEq.mpr (hθ.outside hx)

theorem calibration (D : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (hi : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F) (hθ : Cutoff Ω θ)
    (hr : regularOn F θ) (hc : tsupport θ ⊆ c.chart.source) (hf : Transition Ω f) :
    (∫ x, (1-f x) * gain D F θ x ∂D.volume) ≤
      cost D (fun _ => 1) f - area D Ω (fun _ => 1) := by
  let test := fun x => (1-f x) * normalWeight D F θ x
  have ht : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ test :=
    (contMDiff_const.sub hf.smooth).mul (weight_smooth D hF hθ.smooth hr)
  have hk : HasCompactSupport test := by
    apply compact_defect hf
    intro x hx
    simp [normalWeight,hθ.zero _ (fun hm => hx (subset_closure hm))]
  have hsub : tsupport test ⊆ c.chart.source :=
    tsupport_mul_subset_right.trans ((weight_support D F θ).trans hc)
  have he := c.integral_scalarGreenIntegrand_eq_zero D hi F test hF ht hk hsub
  have hgreen : Integrable (D.scalarGreenIntegrand F test) D.volume :=
    (D.continuous_integrableOn_compact (D.scalarGreenIntegrand_continuous hF ht)
        hk).integrable_of_forall_notMem_eq_zero
      (fun _ hx => D.scalarGreenIntegrand_eq_zero_of_notMem_tsupport _ _ hx)
  have ht' : Integrable (fun x => θ x * speed D f x) D.volume :=
    integrable_speed D hf hθ.smooth.continuous
  have hd : Integrable (fun x => (1-f x) * speed D θ x) D.volume := by
    simpa only [one_pow,one_mul] using
      (integrable_defect D hf hθ (U:=fun _ => 1) continuous_const)
  have hg := gain_integrable D hF hθ hr hf
  have hb : (∫ x, (1-f x) * gain D F θ x ∂D.volume) +
      (∫ x, (1-f x) * speed D θ x ∂D.volume) ≤
      (∫ x, D.scalarGreenIntegrand F test x ∂D.volume) +
      ∫ x, θ x * speed D f x ∂D.volume := by
    rw [← integral_add hg hd,← integral_add hgreen ht']
    apply integral_mono (hg.add hd) (hgreen.add ht')
    intro x
    dsimp only [Pi.add_apply,gain,test]
    rw [green_product D hF hθ.smooth hr hf.smooth]
    linarith only [mul_le_mul_of_nonneg_left (d_normal_le D f F x) (hθ.bounds x).1]
  have htr := trace D hf hθ (U:=fun _ => 1) continuous_const
  simp only [one_pow,one_mul] at htr
  linarith only [htr,hb,he]

end Diffuse

end JSPPenrose.BrayHalf

