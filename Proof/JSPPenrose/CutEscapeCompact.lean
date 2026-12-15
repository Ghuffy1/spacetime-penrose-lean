import JSPPenrose.CutEscapeIntegral
import JSPPenrose.CutEscapeFunction
import JSPPenrose.AMOuterMinPhase

/-! No limiting minimizing region can reach arbitrarily far along the asymptotic end. -/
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

variable {η : X → ℝ} {e : AsymptoticEnd X}
open scoped Classical
namespace Escape
open SmoothInitialData

open SmoothPositivePartApproximation Filter Topology
variable [ConnectedSpace X]

theorem confining_field (hd : e.HasRequiredDecay d) (hk : e.compactSet.Nonempty) :
    ∃ g : X → ℝ, Barrier d g ∧ ∀ᶠ x in cocompact X, rise g x = 1 := by
  obtain ⟨G,hG,hT,hfar⟩ := exhaustion hd hk
  obtain ⟨K,hK,ha⟩ := mem_cocompact.mp hfar
  obtain ⟨B,hB⟩ := (hK.image hG.continuous).bddAbove
  let g : X → ℝ := fun x => G x - (B+2)
  have hg : C∞ g := hG.sub contMDiff_const
  have hs : tsupport (rise g) ⊆ {x | B+1 ≤ G x} := by
    apply closure_minimal _ (isClosed_le continuous_const hG.continuous)
    intro x hx
    by_contra hn
    have h : G x < B+1 := lt_of_not_ge hn
    have hh : 1 / ((0:ℕ)+1:ℝ) ≤ (-g) x := by
      simp only [Pi.neg_apply,g,Nat.cast_zero,zero_add,div_one]
      linarith
    exact hx (down_right (by norm_num : 0 < 1 / ((0:ℕ)+1:ℝ)) hh)
  have he (x) (hx : x ∈ tsupport (rise g)) :
      (𝓡∂ 3).IsInteriorPoint x ∧ ∂₃ G x ≠ 0 ∧ 0 < d.levelMeanCurvature G x := by
    apply ha
    intro h
    exact (show B+1 ≤ G x from hs hx).not_gt
      (lt_of_le_of_lt (hB (mem_image_of_mem G h)) (lt_add_one _))
  refine ⟨g,⟨hg,?_,fun {_} h => (he _ h).1,?_⟩,?_⟩
  · intro x hx
    change ∂₃ (fun x => G x - (B+2)) x ≠ 0
    rw [mvfderiv_fun_sub (hG.mdifferentiable (by simp) x) mdifferentiableAt_const,
      mvfderiv_const,sub_zero]
    exact (he x hx).2.1
  · intro x hx
    exact (he x hx).2.2.trans_eq (d.levelMeanCurvature_sub_const G hG (B+2) x).symm
  · filter_upwards [hT.eventually (eventually_ge_atTop (B+2))] with x hx
    exact down_left (by norm_num : 0 < 1 / ((0:ℕ)+1:ℝ))
      (show (-g) x ≤ 0 from neg_nonpos.mpr (sub_nonneg.mpr hx))

theorem compact_phase (hd : e.HasRequiredDecay d) (hk : e.compactSet.Nonempty)
    (h : Minimizer d E) : IsCompact (phase d E) := by
  obtain ⟨g,hg,ht⟩ := confining_field hd hk
  obtain ⟨K,hK,h₁⟩ := mem_cocompact.mp ht
  apply hK.of_isClosed_subset (phase_closed d E)
  intro x hx
  by_contra hn
  have hr : rise g x = 1 := h₁ hn
  have hs : x ∈ tsupport (rise g) :=
    subset_closure (show rise g x ≠ 0 by rw [hr]; norm_num)
  have he := hg.phase_zero e h hx
  rw [hg.gain_eq hs,hr,one_mul] at he
  exact (hg.mean x hs).ne' he

end Escape
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
