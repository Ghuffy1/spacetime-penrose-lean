import JSPPenrose.AMOuterMinCalibration

/-! Integrability on compact windows and restriction of the local comparison. -/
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

theorem integrable_miss (D : SmoothInitialData M) (hs : IsCompact S)
    (hE : MeasurableSet E) (hf : SmoothUnit f) :
    IntegrableOn (miss E f) S D.volume := by
  have h : IntegrableOn (fun _ => (1:ℝ)) S D.volume :=
    integrableOn_const (D.volume_compact_lt_top hs).ne
  exact ((D.continuous_integrableOn_compact hf.1.continuous hs).sub (h.indicator hE)).abs

theorem integrable_residual (D : SmoothInitialData M) (hs : IsCompact S)
    (hE : MeasurableSet E) (hf : SmoothUnit f) (hψ : SmoothUnit ψ) :
    IntegrableOn (residual E ψ f) S D.volume := by
  have ht := integrable_miss D hs hE hf
  refine ht.mono' (((cutoff_unit hψ).1.continuous.aestronglyMeasurable).mul ht.1)
    (Eventually.of_forall fun x => ?_)
  have hm : 0 ≤ miss E f x := abs_nonneg _
  rw [Real.norm_eq_abs,residual,abs_of_nonneg (mul_nonneg ((cutoff_unit hψ).2 x).1 hm)]
  exact mul_le_of_le_one_left hm ((cutoff_unit hψ).2 x).2

theorem integrable_cost (D : SmoothInitialData M) (hs : IsCompact S)
    (hψ : SmoothUnit ψ) (hf : SmoothUnit f) :
    IntegrableOn (cost D ψ f) S D.volume :=
  D.continuous_integrableOn_compact ((cutoff_unit hψ).1.continuous.mul (speed_cont D hf.1)) hs

theorem integrable_discrepancy (D : SmoothInitialData M) (hs : IsCompact S)
    (hψ : SmoothUnit ψ) (hv : SmoothUnit v) (hf : SmoothUnit f) :
    IntegrableOn (discrepancy D ψ v f) S D.volume :=
  D.continuous_integrableOn_compact ((speed_cont D (cutoff_unit hψ).1).mul
    ((hv.1.continuous.sub hf.1.continuous).abs)) hs

theorem compare_restrict (h : Compare D f ε)
    (hi : c.chart.source ⊆ (𝓡∂ 3).interior M) (hs : S ⊆ c.chart.source)
    (hc : IsCompact S) (hψ : SmoothUnit ψ) (ht : tsupport ψ ⊆ S) (hv : SmoothUnit v) :
    (∫ x in S, cost D ψ f x ∂D.volume) ≤
      (∫ x in S, cost D ψ v x ∂D.volume) + (∫ x in S, discrepancy D ψ v f x ∂D.volume) + ε := by
  have hk := (cutoff_support ψ).trans ht
  have hcost : ∀ g : M → ℝ, ∀ x ∉ S, cost D ψ g x = 0 :=
    fun _ _ hx => by rw [cost,image_eq_zero_of_notMem_tsupport (mt (@hk _) hx),zero_mul]
  have hd : ∀ x ∉ S, discrepancy D ψ v f x = 0 := by
    intro x hx
    have h₀ : cutoff ψ =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp (mt (@hk _) hx)
    rw [discrepancy,speed_zero D h₀,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hcost f),
      setIntegral_eq_integral_of_forall_compl_eq_zero (hcost v),
      setIntegral_eq_integral_of_forall_compl_eq_zero hd]
  exact h c _ v (cutoff_unit hψ) (hc.of_isClosed_subset (isClosed_tsupport _) hk) (hk.trans hs)
    ((hk.trans hs).trans hi) hv

def errorL1 (D : SmoothInitialData M) (E S : Set M) (f : M → ℝ) :=
  ∫ x in S, miss E f x ∂D.volume

theorem errorL1_nonneg (D : SmoothInitialData M) (E S : Set M) (f : M → ℝ) :
    0 ≤ errorL1 D E S f := integral_nonneg (fun _ => abs_nonneg _)

theorem errorL1_core (D : SmoothInitialData M) (hs : IsCompact S)
    (hE : MeasurableSet E) (hf : SmoothUnit f) (hψ : SmoothUnit ψ)
    (hk : K ⊆ S) (hone : ∀ x ∈ K, ψ x = 1) (hm : MeasurableSet K) :
    errorL1 D E K f ≤ ∫ x in S, residual E ψ f x ∂D.volume := by
  have h : errorL1 D E K f = ∫ x in K, residual E ψ f x ∂D.volume := by
    exact setIntegral_congr_fun hm (fun x hx => by simp only [residual,cutoff,hone x hx,one_mul])
  rw [h]
  exact setIntegral_mono_set (integrable_residual D hs hE hf hψ)
    (Eventually.of_forall (fun x => mul_nonneg ((cutoff_unit hψ).2 x).1 (abs_nonneg _))) (Eventually.of_forall fun _ h => hk h)

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
