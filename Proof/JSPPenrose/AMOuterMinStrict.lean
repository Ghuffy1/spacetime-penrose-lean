import JSPPenrose.AMOuterMinGain

/-! An outer support of a calibrated phase cannot have strictly positive mean curvature. -/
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

open BrayHalf.Diffuse (gain regularOn gain_continuous gain_compact gain_zero
  gain_monotone mean_continuous select_cut)
variable [SigmaCompactSpace M]

theorem support_integral (hE : MeasurableSet E) (hp : p ∈ phase D E)
    (hg : Continuous g) (hc : HasCompactSupport g)
    (hn : ∀ x ∈ phase D E, 0 ≤ g x) (h : (∫ x in E, g x ∂D.volume) ≤ 0) :
    g p ≤ 0 := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have ha : 0 ≤ᵐ[D.volume.restrict E] g := by
    filter_upwards [ae_restrict_mem hE,ae_restrict_of_ae (ae_phase D hE)]
      with x hx hh using hn x (hh hx)
  by_contra! hv
  apply h.not_gt
  rw [integral_pos_iff_support_of_nonneg_ae ha
    ((hg.integrable_of_hasCompactSupport (μ:=D.volume) hc).integrableOn)]
  rw [phase_support,Measure.mem_support_iff_forall] at hp
  exact hp _
    (hg.continuousAt.eventually_ne hv.ne')

theorem NonpositiveGain.strict (h : NonpositiveGain D E S) (hE : MeasurableSet E)
    (hs : S ∈ 𝓝 p) (hp : p ∈ phase D E)
    (hF : C∞ F) (h0 : F p = 0) (hr : mvfderiv (I:=𝓡∂ 3) F p ≠ 0)
    (hsep : ∀ᶠ x in 𝓝 p, x ∈ phase D E → x ≠ p → F x < 0) :
    D.levelMeanCurvature F p ≤ 0 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  by_contra! hpos
  have hnear : ∀ᶠ x in 𝓝 p, x ∈ S ∧ mvfderiv (I:=𝓡∂ 3) F x ≠ 0 ∧
      0 < D.levelMeanCurvature F x ∧ (x ∈ phase D E → x ≠ p → F x < 0) := by
    filter_upwards [hs,regular_near D hF hr,
      (mean_continuous D hF hr).eventually (lt_mem_nhds hpos),hsep] with x hx hv hm hs'
    exact ⟨hx,hv,hm,hs'⟩
  obtain ⟨K,hK,hk,hsub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hnear)
  have hk' := hsub.trans interior_subset
  obtain ⟨ρ,hρ,hb,hsupp,he⟩ := BrayHalf.Diffuse.bump hK hk
  obtain ⟨A,ha,hop,hpA⟩ := mem_nhds_iff.mp he
  let B := (K ∩ phase D E) \ A
  have hB : IsCompact B :=
    (hK.inter_right (phase_closed D E)).inter_right hop.isClosed_compl
  obtain ⟨χ,hχ,hm,hval,hposχ,hz⟩ := select_cut hB hF.continuous
    (fun x hx => (hk' hx.1.1).2.2.2 hx.1.2 (fun he => hx.2 (he ▸ hpA)))
  let θ : M → ℝ := fun x => ρ x * χ (F x)
  have ht : tsupport θ ⊆ K := tsupport_mul_subset_left.trans hsupp
  have hθ : SmoothUnit θ :=
    ⟨hρ.mul (hχ.comp_contMDiff hF),fun x =>
      ⟨mul_nonneg (hb x).1 (hval _).1,
        (mul_le_mul_of_nonneg_right (hb x).2 (hval _).1).trans
          (by rw [one_mul]; exact (hval _).2)⟩⟩
  have hc : HasCompactSupport θ := hK.of_isClosed_subset (isClosed_tsupport _) ht
  have hreg : regularOn F θ := fun x hx => (hk' (ht hx)).2.1
  have heθ (x : M) (hx : x ∈ A) : θ =ᶠ[𝓝 x] χ ∘ F := by
    filter_upwards [hop.mem_nhds hx] with y hy
    have h1 : ρ y = 1 := ha hy
    exact show ρ y * χ (F y) = χ (F y) by rw [h1,one_mul]
  have hn (x : M) (hx : x ∈ phase D E) : 0 ≤ gain D F θ x := by
    by_cases hh : x ∈ tsupport θ
    · by_cases hA : x ∈ A
      · rw [gain_monotone D hF hχ hm hθ.1 (heθ x hA) (hreg _ hh)]
        exact mul_nonneg (hθ.2 _).1 (hk' (ht hh)).2.2.1.le
      have he' := hz x ⟨⟨ht hh,hx⟩,hA⟩
      exfalso
      apply (show x ∉ tsupport θ from notMem_tsupport_iff_eventuallyEq.mpr ?_) hh
      filter_upwards [he'] with y hy
      exact show ρ y * χ (F y) = 0 by rw [show χ (F y) = 0 from hy,mul_zero]
    exact (gain_zero D F hh).ge
  have hl := support_integral hE hp (gain_continuous D hF hθ.1 hreg) (gain_compact D F hc)
    hn (h F θ hF hθ hc (fun _ hh => (hk' (ht hh)).1) hreg)
  rw [gain_monotone D hF hχ hm hθ.1 (heθ p hpA) hr] at hl
  have hpθ : 0 < θ p := by
    rw [(heθ p hpA).eq_of_nhds,Function.comp_apply,h0]
    exact hposχ
  exact (mul_pos hpθ hpos).not_ge hl

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
