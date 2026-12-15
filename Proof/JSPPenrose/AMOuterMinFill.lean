import JSPPenrose.AMOuterMinGain

/-! Both interior phases obey the one-sided comparison. -/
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

variable {θ : M → ℝ} {L₀ : ℕ → M → ℝ}

theorem local_compl (h : LocalL1 D E L₀) :
    LocalL1 D Eᶜ (fun n x => 1-L₀ n x) := by
  intro K hK
  refine (h K hK).congr' (Eventually.of_forall fun n => ?_)
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  dsimp only
  by_cases he : x ∈ E
  · rw [indicator_of_mem he,indicator_of_notMem (show x ∉ Eᶜ from not_not.mpr he),sub_zero]
    exact abs_sub_comm _ _
  · simp [he]

theorem local_cancel (h : LocalL1 D E L₀) :
    LocalL1 D E (fun n x => 1-(1-L₀ n x)) := by
  simpa only [sub_sub_cancel] using h

theorem chart_green (D : SmoothInitialData M) (hi : c.chart.source ⊆ (𝓡∂ 3).interior M)
    (hf : C∞ f) (hF : C∞ F) (hw : C∞ u) (hk : HasCompactSupport u)
    (hs : tsupport u ⊆ c.chart.source) :
    (∫ x, D.scalarGreenIntegrand F (fun y => (1-f y) * u y) x ∂D.volume) = 0 :=
  c.integral_scalarGreenIntegrand_eq_zero D (fun _ h => hi h) F _ hF
    ((contMDiff_const.sub hf).mul hw) hk.mul_left (tsupport_mul_subset_right.trans hs)

theorem one_minus_speed (D : SmoothInitialData M) (hf : C∞ f) (x : M) :
    speed D (fun y => 1-f y) x = speed D f x := by
  have he : D.gradient (fun _ => 1) x = 0 := by
    rw [D.gradient_eq_zero_iff,mvfderiv_const]
  rw [speed,speed,D.gradient_sub _ _ contMDiff_const hf,he,zero_sub,D.tangentNorm_neg]

theorem fills_both (hi : c.chart.source ⊆ (𝓡∂ 3).interior M)
    (hf : SmoothUnit f) (h : Compare D f ε) :
    FillsIn D c.chart.source f ε ∧ FillsIn D c.chart.source (fun y => 1-f y) ε := by
  have h0 : SmoothUnit (fun _ : M => (0:ℝ)) := ⟨contMDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have h1 : SmoothUnit (fun _ : M => (1:ℝ)) := ⟨contMDiff_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hz (a : ℝ) (x : M) : speed D (fun _ => a) x = 0 :=
    speed_zero D (EventuallyEq.refl _ _)
  constructor
  · refine ⟨hf.1,?_,fun _ _ => chart_green D hi hf.1⟩
    intro θ hθ hk hs
    have hu := h c _ _ hθ hk hs (hs.trans hi) h1
    have he (x : M) : speed D θ x * |1-f x| = (1-f x) * speed D θ x := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hf.2 x).2),mul_comm]
    simpa only [hz,mul_zero,integral_zero,zero_add,he] using hu
  · have hsmooth : C∞ (fun y => 1-f y) := contMDiff_const.sub hf.1
    refine ⟨hsmooth,?_,fun _ _ => chart_green D hi hsmooth⟩
    intro θ hθ hk hs
    have hu := h c _ _ hθ hk hs (hs.trans hi) h0
    have he (x : M) : speed D θ x * |0-f x| = f x * speed D θ x := by
      rw [zero_sub,abs_neg,abs_of_nonneg (hf.2 x).1,mul_comm]
    simpa only [hz,mul_zero,integral_zero,zero_add,he,one_minus_speed D hf.1,
      sub_sub_cancel] using hu

theorem Optimal.both (h : Optimal D E) (hi : c.chart.source ⊆ (𝓡∂ 3).interior M) :
    NonpositiveGain D E c.chart.source ∧ NonpositiveGain D Eᶜ c.chart.source := by
  obtain ⟨hE,V,ε,hV,hL,he,h⟩ := h
  have H (n) := fills_both hi (hV n) (h n)
  exact ⟨gain_nonpositive hE (local_cancel hL) he (fun n => (H n).2),
    gain_nonpositive hE.compl (local_compl hL) he (fun n => (H n).1)⟩

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
