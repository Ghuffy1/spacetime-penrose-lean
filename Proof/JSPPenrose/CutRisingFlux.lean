import JSPPenrose.CutRising

/-! Choosing the gradient coefficient so the localized scalar Green density points strictly outward at a prescribed graph point. -/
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


namespace Rising

variable {k c A B : ℝ}

def rate (D : SmoothInitialData X) (g η : X → ℝ) (k : ℝ) (x : X) :=
  k * speed D g x ^ 2 + 2 * ∂₃ η x (D.gradient g x)

lemma pair (D : SmoothInitialData X) (hg : C∞ g) (he : C∞ η) (k : ℝ) (x : X) :
    ∂₃ (height g η k) x (D.gradient g x) = rate D g η k x := by
  have hu := hg.mdifferentiable (by simp) x
  have hv := he.mdifferentiable (by simp) x
  have hk : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun _ : X => k) x := mdifferentiableAt_const
  have h₂ : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun _ : X => (2:ℝ)) x := mdifferentiableAt_const
  unfold height rate speed
  erw [D.tangentNorm_sq,D.gradient_pairing,
    mvfderiv_fun_sub ((hk.mul hu).add (h₂.mul hv)) mdifferentiableAt_const,
    mvfderiv_fun_add (hk.mul hu) (h₂.mul hv),mvfderiv_fun_mul hk hu,mvfderiv_fun_mul h₂ hv]
  simp only [mvfderiv_const,add_apply,sub_apply,smul_apply,smul_eq_mul,zero_apply]
  ring

lemma flux_eq (D : SmoothInitialData X) (hg : C∞ g) (he : C∞ η) (k : ℝ) (x : X) :
    D.scalarGreenIntegrand g (test g η k) x =
      rise (height g η k x) * D.scalarGreenIntegrand g η x +
        η x * (deriv rise (height g η k x) * rate D g η k x) := by
  have hh := height_smooth hg he k
  have h₁ : ∂₃ (rise ∘ height g η k) x (D.gradient g x) =
      deriv rise (height g η k x) * rate D g η k x := by
    rw [← D.gradient_pairing,D.gradient_smooth_scalar_comp smooth hh,map_smul,smul_apply,
      smul_eq_mul,D.gradient_pairing,pair D hg he]
  exact (product_green D he (smooth.contMDiff.comp hh) g x).trans (by rw [h₁]; rfl)

lemma choose (D : SmoothInitialData X) (hg : C∞ g) (he : C∞ η) (hc : HasCompactSupport η)
    (hr : ∀ y ∈ tsupport η, ∂₃ g y ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ y ∈ tsupport η,
      2 * |D.scalarGreenIntegrand g η y| < rate D g η k y := by
  have hG := D.scalarGreenIntegrand_continuous hg he
  have hd : Continuous (fun y => ∂₃ η y (D.gradient g y)) := by
    suffices C∞ (fun y => ∂₃ η y (D.gradient g y)) from this.continuous
    exact fun x => (he x).mvfderiv (D.gradient_smooth (hg x)) (by simp)
  let L := fun y => (2 * |D.scalarGreenIntegrand g η y| - 2 * ∂₃ η y (D.gradient g y)) /
    speed D g y ^ 2
  have hs (y : X) (hy : y ∈ tsupport η) : 0 < speed D g y ^ 2 :=
    pow_pos (D.gradient_norm_pos (hr y hy)) _
  have hl : ContinuousOn L (tsupport η) :=
    ((hG.abs.const_mul 2).sub (hd.const_mul 2)).continuousOn.div
      ((speed_cont D hg).pow 2).continuousOn (fun y hy => (hs y hy).ne')
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport η) from hc).exists_bound_of_continuousOn hl
  refine ⟨|B|+1,by positivity,?_⟩
  intro y hy
  have ha : L y < |B|+1 :=
    (((le_abs_self (L y)).trans (hB y hy)).trans (le_abs_self B)).trans_lt (lt_add_one _)
  exact sub_lt_iff_lt_add.mp ((div_lt_iff₀ (hs y hy)).mp ha)

end Rising
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
