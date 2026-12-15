import JSPPenrose.CutRisingFlux

/-! A sublevel through a regular phase point has a strictly positive compact flux test. -/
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

lemma positive_test (D : SmoothInitialData X) (hg : C∞ g) (he : SmoothUnit η)
    (hc : HasCompactSupport η) (hr : ∀ y ∈ tsupport η, ∂₃ g y ≠ 0)
    (hz : g x = 0) (hx : η x = 1) :
    ∃ k, 0 < D.scalarGreenIntegrand g (test g η k) x ∧
      ∀ y ∈ tsupport η, g y ≤ 0 → 0 ≤ D.scalarGreenIntegrand g (test g η k) y := by
  obtain ⟨k,hk,hd⟩ := choose D hg he.1 hc hr
  have h (y : X) (hy : y ∈ tsupport η) (hb : 1/2 ≤ η y) :
      0 ≤ D.scalarGreenIntegrand g (test g η k) y ∧
      (0 < rise (height g η k y) → 0 < D.scalarGreenIntegrand g (test g η k) y) := by
    rw [flux_eq D hg he.1]
    exact good (hd y hy) hb
  refine ⟨k,?_,?_⟩
  · apply (h x (subset_closure (show η x ≠ 0 by rw [hx]; norm_num)) (by rw [hx]; norm_num)).2
    rw [height,hz,hx]
    norm_num
    exact positive
  intro y hy hgy
  by_cases ha : 1/2 ≤ η y
  · exact (h y hy ha).1
  have hh : height g η k y < 0 := by
    unfold height
    linarith only [mul_nonpos_of_nonneg_of_nonpos hk.le hgy,ha]
  simp [flux_eq D hg he.1,(flat hh).1,(flat hh).2]

theorem positive_integral (h : Level.Matches d E g U) (hm : MeasurableSet E)
    (hp : x ∈ phase d E) (hg : C∞ g) (hz : g x = 0) (he : SmoothUnit η)
    (hc : HasCompactSupport η) (ht : tsupport η ⊆ U)
    (hr : ∀ y ∈ tsupport η, ∂₃ g y ≠ 0) (hx : η x = 1) :
    ∃ k, 0 < ∫ y in E, d.scalarGreenIntegrand g (test g η k) y ∂d.volume := by
  obtain ⟨k,hk,hb⟩ := positive_test d hg he hc hr hz hx
  let L := d.scalarGreenIntegrand g (test g η k)
  have hs : tsupport (test g η k) ⊆ tsupport η := tsupport_mul_subset_right
  have hl : tsupport L ⊆ tsupport η := (Joint.green_support d g _).trans hs
  have hL : Continuous L := d.scalarGreenIntegrand_continuous hg (test_smooth hg he.1 k)
  have hc' : HasCompactSupport L := hc.of_isClosed_subset (isClosed_tsupport _) hl
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  have hi : IntegrableOn L E d.volume := (hL.integrable_of_hasCompactSupport hc').integrableOn
  have ha : 0 ≤ᵐ[d.volume.restrict E] L := by
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae h] with y hy h'
    by_cases hS : y ∈ tsupport η
    · exact hb y hS ((h' (ht hS)).mp hy)
    exact (image_eq_zero_of_notMem_tsupport (mt (fun h => hl h) hS)).ge
  refine ⟨k,?_⟩
  change 0 < ∫ y in E, L y ∂d.volume
  rw [integral_pos_iff_support_of_nonneg_ae ha hi,Measure.restrict_apply
    (show MeasurableSet (Function.support L) from (isOpen_ne_fun hL continuous_const).measurableSet)]
  exact hp (Function.support L)
    (hL.continuousAt.eventually (eventually_ne_nhds (show L x ≠ 0 from hk.ne')))

end Rising
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
