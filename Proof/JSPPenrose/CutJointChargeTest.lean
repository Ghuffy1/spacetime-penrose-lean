import JSPPenrose.CutJointCalibration

/-! Positive compact Green tests detect area in every open neighborhood supporting the test. -/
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


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

open TopologicalSpace

namespace Joint

variable {s t : joint d e W}


omit [IsManifold (𝓡∂ 3) ∞ X] [T2Space X] in
lemma rescale (he : C∞ η) (hc : HasCompactSupport η) (hp : ∀ x, 0 ≤ η x) :
    ∃ c : ℝ, 0 < c ∧ SmoothUnit (fun x => c * η x) := by
  obtain ⟨B,hB⟩ := he.continuous.bounded_above_of_compact_support hc
  have hp' : 0 < |B|+1 := by positivity
  refine ⟨(|B|+1)⁻¹,by positivity,contMDiff_const.mul he,?_⟩
  intro x
  exact ⟨mul_nonneg (by positivity) (hp x),(inv_mul_le_iff₀ hp').mpr (by
    rw [mul_one]
    exact ((le_abs_self _).trans (hB x)).trans ((le_abs_self _).trans (lt_add_one _).le))⟩

omit [T2Space X] in
lemma scale_green (D : SmoothInitialData X) (g : X → ℝ) (he : C∞ η) (c : ℝ) (x : X) :
    D.scalarGreenIntegrand g (fun y => c * η y) x = c * D.scalarGreenIntegrand g η x := by
  rw [product_green D he (f:=fun _ => c) contMDiff_const,mvfderiv_const]
  simp

variable [ConnectedSpace X] (hb : ((𝓡∂ 3).boundary X).Nonempty)

theorem charge_test (t : joint d e W) (hg : C∞ g) (he : C∞ η)
    (hp : ∀ x, 0 ≤ η x) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ (𝓡∂ 3).interior X) (ht : tsupport η ⊆ U)
    (hpos : 0 < ∫ x in region hb t, d.scalarGreenIntegrand g η x ∂d.volume) :
    0 < μ t U := by
  obtain ⟨c,hc₀,hu⟩ := rescale he hc hp
  have hs : tsupport (fun x => c * η x) ⊆ tsupport η :=
    tsupport_mul_subset_right (f:=fun _ => c)
  have H := signed_le hb t hg hu hc.mul_left (hs.trans hi)
  simp_rw [scale_green d g he c,integral_const_mul] at H
  have h : 0 < ∫ x, c * η x * speed d g x ∂μ t :=
    (mul_pos hc₀ hpos).trans_le H
  have hi' := integrable_μ t (f:=fun x => c * η x * speed d g x)
    (hu.1.continuous.mul (speed_cont d hg)) hc.mul_left.mul_right
  rw [integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (hu.2 x).1 (show 0 ≤ speed d g x from d.tangentNorm_nonneg _ _)) hi'] at h
  refine h.trans_le (measure_mono ?_)
  intro y hy
  exact ht (subset_closure (show η y ≠ 0 from fun h => hy (by simp [h])))
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
