import JSPPenrose.CutLevelStep

/-! Exact weighted gradient balance for a smooth approximation to a local defining function. -/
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


namespace Level

lemma balance (e : AsymptoticEnd X) (D : SmoothInitialData X) (hg : C∞ g)
    (he : C∞ η) (hc : HasCompactSupport η) (hi : tsupport η ⊆ (𝓡∂ 3).interior X) (n : ℕ) :
    energy D (fun x => η x * speed D g x) (step g n) =
      ∫ x, D.scalarGreenIntegrand g η x * step g n x ∂D.volume := by
  let v := step g n
  have hv : C∞ v := (unit hg n).1
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have ht : tsupport (fun x => v x * η x) ⊆ tsupport η := tsupport_mul_subset_right
  have hz : (∫ x, D.scalarGreenIntegrand g (fun y => v y * η y) x ∂D.volume) = 0 :=
    (D.integral_scalarGreenIntegrand_compact_test e g (fun x => v x * η x)
      hg (hv.mul he) hc.mul_left).2.2.trans (Joint.vanish_wall D g (ht.trans hi))
  have hG : HasCompactSupport (D.scalarGreenIntegrand g η) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (Joint.green_support D g η)
  have hj : Integrable (fun x => D.scalarGreenIntegrand g η x * v x) D.volume :=
    ((D.scalarGreenIntegrand_continuous hg he).mul hv.continuous).integrable_of_hasCompactSupport
      hG.mul_right
  have hk : Integrable (fun x => η x * speed D g x * speed D v x) D.volume :=
    ((he.continuous.mul (speed_cont D hg)).mul
      (speed_cont D hv)).integrable_of_hasCompactSupport hc.mul_right.mul_right
  have h : D.scalarGreenIntegrand g (fun y => v y * η y) =
      fun x => D.scalarGreenIntegrand g η x * v x - η x * speed D g x * speed D v x := by
    funext x
    rw [product_green D he hv,direction D hg n]
    dsimp only [v]
    ring
  rw [h,integral_sub hj hk,sub_eq_zero] at hz
  exact hz.symm

lemma limit (e : AsymptoticEnd X) (D : SmoothInitialData X) (hg : C∞ g)
    (he : C∞ η) (hc : HasCompactSupport η) (hi : tsupport η ⊆ (𝓡∂ 3).interior X) :
    Tendsto (fun n => energy D (fun x => η x * speed D g x) (step g n)) atTop
      (𝓝 (∫ x in sub g, D.scalarGreenIntegrand g η x ∂D.volume)) := by
  have hG : HasCompactSupport (D.scalarGreenIntegrand g η) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (Joint.green_support D g η)
  exact (probe D hg (D.scalarGreenIntegrand_continuous hg he) hG).congr'
    (Eventually.of_forall fun n => (balance e D hg he hc hi n).symm)

end Level
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
