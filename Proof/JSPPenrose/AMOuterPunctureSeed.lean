import JSPPenrose.AMOuterPunctureChart

/-! Extend the squared coordinate radius to a smooth function equal to one off compact and zero only at the center. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {c : SmoothCoordinateChart X} {f g : X → ℝ} {p : X} {x y z : SpatialPoint}
    {s t r a : ℝ}
local notation "V" => SpatialPoint
local notation "I₃" => (𝓡∂ 3)
local notation "I₁" => 𝓘(ℝ,ℝ)

namespace Puncture

theorem seed_exists [SigmaCompactSpace X] (hz : 0 ∈ c.chart.target)
    (hm : c.metricInCoordinates d 0 = 1) : ∃ g, Seed d c g := by
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I₃
  let o := c.chart.symm 0
  have ho : o ∈ c.chart.source := c.chart.map_target hz
  have h₀ : c.chart o = 0 := c.chart.right_inv hz
  have hn : ∀ᶠ q in 𝓝 o, ‖c.chart q‖ < 1 :=
    (c.chart.continuousAt ho).norm.eventually_lt continuousAt_const (by simp [h₀])
  obtain ⟨U,hU,hu,hp⟩ := mem_nhds_iff.mp ((c.chart.open_source.eventually_mem ho).and hn)
  obtain ⟨K,hK,hi,hk⟩ := exists_compact_between isCompact_singleton hu (singleton_subset_iff.mpr hp)
  obtain ⟨ρ,hρ,h0,h1⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    I₃ isClosed_singleton hi (n := (⊤:ℕ∞))
  let g := fun p => 1 - ρ p * (1 - ‖c.chart p‖ ^ 2)
  have he (p) (hp : p ∉ K) : g p = 1 := by simp [g,h0 p hp]
  refine ⟨g,hz,hm,?_,?_,?_,?_,?_⟩
  · intro p
    by_cases h : p ∈ K
    · have hs := c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds (hU (hk h)).1)
      have hx := (contDiff_norm_sq ℝ (E:=V)).contMDiff.contMDiffAt.comp p hs
      exact contMDiffAt_const.sub ((ρ.property p).mul (contMDiffAt_const.sub hx))
    · apply (contMDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.eventually_mem h] with p hp
      exact he p hp
  · intro p
    by_cases h : p ∈ K
    · have ht := (hU (hk h)).2
      have ht' : ‖c.chart p‖^2 ≤ 1 := by nlinarith [norm_nonneg (c.chart p)]
      have hρ₀ := (h1 p).1
      have hρ₁ := (h1 p).2
      exact ⟨sub_nonneg.mpr (mul_le_one₀ hρ₁ (sub_nonneg.mpr ht') (by nlinarith)),
        sub_le_self _ (mul_nonneg hρ₀ (sub_nonneg.mpr ht'))⟩
    · rw [he p h]
      simp
  · apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra h
    exact hp (sub_eq_zero.mpr (he p h).symm)
  · have ho' := hρ.filter_mono (nhds_le_nhdsSet (mem_singleton o))
    filter_upwards [c.chart.open_target.eventually_mem hz,
      (c.chart.continuousAt_symm hz).tendsto.eventually ho'] with x hx h
    simp [g,h,c.chart.right_inv hx]
  · intro p hp
    have hv : ‖c.chart p‖^2 ≤ g p := by
      by_cases h : p ∈ K
      · have ht := (hU (hk h)).2
        have ht' : ‖c.chart p‖^2 ≤ 1 := by nlinarith [norm_nonneg (c.chart p)]
        unfold g
        nlinarith only [mul_nonneg (sub_nonneg.mpr (h1 p).2) (sub_nonneg.mpr ht')]
      · exact False.elim (one_ne_zero ((he _ h).symm.trans hp))
    have hs : p ∈ c.chart.source := (hU (hk
      (show p ∈ K by by_contra h; exact one_ne_zero ((he _ h).symm.trans hp)))).1
    rw [hp] at hv
    have ht := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv (sq_nonneg _)))
    exact (c.chart.left_inv hs).symm.trans (congrArg c.chart.symm ht)

end Puncture

end NullEnd
end JSPPenrose.FixedProfileJet.ExhaustionData
