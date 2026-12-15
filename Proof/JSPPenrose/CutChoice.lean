import JSPPenrose.CutDeviation

/-! Selection of thin simultaneous approximations for a sequence of scalar minimizers. -/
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


theorem select (W : CompactExhaustion X) (h : ∀ n, Minimizer d (Z n)) :
    ∃ F, (∀ n, Admissible (F n)) ∧ Thin d F Z W ∧
      Tendsto (fun n => total d (F n)) atTop (𝓝 d.minimumSmoothEnclosingArea) := by
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have hs (n : ℕ) : ∃ f : X → ℝ, Admissible f ∧
      (∫ x in W n, |f x - flag (Z n) x| ∂d.volume) < r n ∧
      dist (total d f) d.minimumSmoothEnclosingArea < r n := by
    obtain ⟨Q,hQ⟩ := h n
    obtain ⟨j,hj,hj'⟩ := (((hQ.converge _ (W.isCompact n)).eventually
      (gt_mem_nhds (hp n))).and (hQ.cost.eventually (ball_mem_nhds _ (hp n)))).exists
    exact ⟨Q j,hQ.adm j,hj,hj'⟩
  choose F hF hthin hcost using hs
  refine ⟨F,hF,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => (hthin n).le)
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun _ => dist_nonneg) (fun n => (hcost n).le)


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
