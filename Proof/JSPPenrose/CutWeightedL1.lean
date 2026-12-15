import JSPPenrose.CutRecord
import JSPPenrose.CutTaperLimit

/-! Testing local L¹ convergence against compact continuous weights and absolute differences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


section
variable {ι : Type*} {l : Filter ι} {H : ι → X → ℝ}

def Near (d : SmoothInitialData X) (E : Set X) (H : ι → X → ℝ) (l : Filter ι) :=
  ∀ K : Set X, IsCompact K →
    Tendsto (fun i => ∫ x in K, |H i x - flag E x| ∂d.volume) l (𝓝 0)

lemma weighted_L1 (D : SmoothInitialData X)
    (hf : ∀ K : Set X, IsCompact K → IntegrableOn f K D.volume)
    (hH : ∀ i (K : Set X), IsCompact K → IntegrableOn (H i) K D.volume)
    (hl : ∀ K : Set X, IsCompact K →
      Tendsto (fun i => ∫ x in K, |H i x - f x| ∂D.volume) l (𝓝 0))
    (he : Continuous η) (hc : HasCompactSupport η) :
    Tendsto (fun i => ∫ x, η x * H i x ∂D.volume) l (𝓝 (∫ x, η x * f x ∂D.volume)) := by
  let K := tsupport η
  have hk : IsCompact K := hc
  have eq (a : X → ℝ) :
      (∫ x in K, η x * a x ∂D.volume) = ∫ x, η x * a x ∂D.volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport η from hx),zero_mul]
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn he.continuousOn
  have ht := (hl K hk).const_mul B
  rw [mul_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => dist_nonneg) ?_
  intro i
  have hi := hH i K hk
  have hj := hf K hk
  dsimp only
  rw [Real.dist_eq,← eq,← eq,← integral_sub
    (IntegrableOn.continuousOn_mul he.continuousOn hi hk)
    (IntegrableOn.continuousOn_mul he.continuousOn hj hk),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae ((IntegrableOn.continuousOn_mul he.continuousOn hi hk).sub
      (IntegrableOn.continuousOn_mul he.continuousOn hj hk)).abs ((hi.sub hj).abs.const_mul B) ?_)
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  change |η x * H i x - η x * f x| ≤ B * |H i x - f x|
  rw [← mul_sub,abs_mul,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB x hx) (abs_nonneg _)

lemma Near.mismatch (h : Near d E H l) (hm : MeasurableSet E)
    (hH : ∀ i (K : Set X), IsCompact K → IntegrableOn (H i) K d.volume)
    (he : Continuous η) (hc : HasCompactSupport η) (hv : Continuous v) :
    Tendsto (fun i => ∫ x, η x * |v x - H i x| ∂d.volume) l
      (𝓝 (∫ x, η x * |v x - flag E x| ∂d.volume)) := by
  apply weighted_L1 d (f:=fun x => |v x - flag E x|) (H:=fun i x => |v x - H i x|)
    (fun K hK => ((d.continuous_integrableOn_compact hv hK).sub (integrable_flag d hK hm)).abs)
    (fun i K hK => ((d.continuous_integrableOn_compact hv hK).sub (hH i K hK)).abs) _ he hc
  intro K hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h K hk)
    (fun i => integral_nonneg fun _ => abs_nonneg _) ?_
  intro i
  have ha := d.continuous_integrableOn_compact hv hk
  have hb := hH i K hk
  have hd := integrable_flag d hk hm
  refine integral_mono (((ha.sub hb).abs.sub (ha.sub hd).abs).abs) ((hb.sub hd).abs) ?_
  intro x
  change abs (|v x - H i x| - |v x - flag E x|) ≤ |H i x - flag E x|
  have ha := abs_abs_sub_abs_le_abs_sub (v x - H i x) (v x - flag E x)
  rwa [sub_sub_sub_cancel_left,abs_sub_comm (flag E x)] at ha

end
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
