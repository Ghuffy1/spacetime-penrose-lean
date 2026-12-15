import JSPPenrose.AMOuterPocketCost

/-! On a compact isolated part of the outer phase all compact Green tests have nonpositive integral. -/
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

open Robinson.Cuts Wall
variable {θ : M → ℝ}

theorem pocket_test (e : AsymptoticEnd M) (hm : Minimizer D E) (hF : C∞ F)
    (hg : C∞ g) (he : SmoothUnit θ) (hc : HasCompactSupport θ)
    (hz : ∀ x ∈ phase D Eᶜ, speed D θ x = 0) :
    (∫ x in Eᶜ, D.scalarGreenIntegrand F (θ*g) x ∂D.volume) ≤ 0 := by
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  let u := θ*g
  have hu : C∞ u := he.1.mul hg
  have hk : HasCompactSupport u := hc.mul_right
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport θ) from hc).exists_bound_of_continuousOn
    (hg.continuous.abs.mul (speed_cont D hF)).continuousOn
  have hb (x) : |u x| * speed D F x ≤ max B 0 * θ x := by
    by_cases hx : x ∈ tsupport θ
    · have hh := (le_abs_self _).trans ((hB x hx).trans (le_max_left B 0))
      rw [show u x = θ x * g x from rfl,abs_mul,abs_of_nonneg (he.2 x).1,mul_assoc,mul_comm]
      exact mul_le_mul_of_nonneg_right hh (he.2 x).1
    simp [u,image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨G,ha⟩ := hm
  have ht := fun (f : M → ℝ) (hf : Continuous f) (h : HasCompactSupport f) =>
    tendsto_weight D ha.meas.compl (fun n => smooth_compl (ha.adm n).unit) (local_compl ha.converge) hf h
  have hl := ht _ (D.scalarGreenIntegrand_continuous hF hu) (pocket_field_compact D F hk)
  have hs := ht _ (speed_cont D he.1) (speed_supp D hc)
  have hs' : (∫ x in Eᶜ, speed D θ x ∂D.volume) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem ha.meas.compl,ae_restrict_of_ae (ae_phase D ha.meas.compl)]
      with x hx hv using hz x (hv hx)
  have hr := (hs.add (ha.cost.sub_const D.minimumSmoothEnclosingArea)).const_mul (max B 0)
  rw [hs',sub_self,add_zero,mul_zero] at hr
  exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n =>
    pocket_estimate e (ha.adm n) hF hu hk he hc (le_max_right _ _) hb)

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
