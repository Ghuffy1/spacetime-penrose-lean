import JSPPenrose.BrayHalfContact

/-! The missing volume of almost minimizers cannot be touched from outside
at a point of the open half by a strictly mean-convex smooth level. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


theorem smooth_obstacle [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) {p : M} (ho : Ω ∈ 𝓝 p)
    (hp : p ∈ residual D Ω (fun _ => 1))
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F) (h0 : F p = 0)
    (hr : mvfderiv (I:=𝓡∂ 3) F p ≠ 0)
    (hsep : ∀ᶠ x in 𝓝 p, x ∈ residual D Ω (fun _ => 1) → x ≠ p → F x < 0) :
    D.levelMeanCurvature F p ≤ 0 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let c := interiorSmoothCoordinateChart p
  have hpc : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (hi _)
  by_contra! hpos
  let S := residual D Ω (fun _ => 1)
  have hreg : ∀ᶠ x in 𝓝 p, mvfderiv (I:=𝓡∂ 3) F x ≠ 0 := by
    filter_upwards [(D.defining_gradient_norm_continuous F hF).continuousAt.eventually_ne
      (D.gradient_norm_pos hr).ne'] with x hx he
    exact hx (by rw [(D.gradient_eq_zero_iff F x).mpr he,D.tangentNorm_zero])
  have hnear : ∀ᶠ x in 𝓝 p, x ∈ Ω ∧ x ∈ c.chart.source ∧ mvfderiv (I:=𝓡∂ 3) F x ≠ 0 ∧
      0 < D.levelMeanCurvature F x ∧ (x ∈ S → x ≠ p → F x < 0) := by
    filter_upwards [ho,c.chart.open_source.mem_nhds hpc,hreg,
      (mean_continuous D hF hr).eventually (lt_mem_nhds hpos),hsep] with x hx hx' hv hm hs
    exact ⟨hx,hx',hv,hm,hs⟩
  obtain ⟨K,hK,hk,hsub⟩ := exists_compact_subset (isOpen_interior)
    (mem_interior_iff_mem_nhds.mpr hnear)
  have hk' := hsub.trans interior_subset
  obtain ⟨ρ,hρ,hb,hsupp,he⟩ := bump hK hk
  obtain ⟨A,ha,hop,hpA⟩ := mem_nhds_iff.mp he
  let B := (K ∩ S) \ A
  have hB : IsCompact B :=
    (hK.inter_right (residual_closed _ _ _)).inter_right hop.isClosed_compl
  obtain ⟨χ,hχ,hm,hval,hposχ,hz⟩ := select_cut hB hF.continuous
    (fun x hx => (hk' hx.1.1).2.2.2.2 hx.1.2 (fun he => hx.2 (he ▸ hpA)))
  let θ : M → ℝ := fun x => ρ x * χ (F x)
  have ht : tsupport θ ⊆ K := tsupport_mul_subset_left.trans hsupp
  have hθ : Cutoff Ω θ := by
    refine ⟨hρ.mul (hχ.comp_contMDiff hF),fun x =>
      ⟨mul_nonneg (hb x).1 (hval _).1,
        (mul_le_mul_of_nonneg_right (hb x).2 (hval _).1).trans
          (by rw [one_mul]; exact (hval _).2)⟩,fun x hx => ?_⟩
    exact image_eq_zero_of_notMem_tsupport (f:=θ) (fun hs => hx (hk' (ht hs)).1)
  have hreg' : regularOn F θ := fun x hx => (hk' (ht hx)).2.2.1
  have heθ (x : M) (hx : x ∈ A) : θ =ᶠ[𝓝 x] χ ∘ F := by
    filter_upwards [hop.mem_nhds hx] with y hy
    have h1 : ρ y = 1 := ha hy
    exact show ρ y * χ (F y) = χ (F y) by rw [h1,one_mul]
  have hg := controlled_gain D c (fun x _ => hi x) hF hθ hreg'
    (fun _ hx => (hk' (ht hx)).2.1) (hK.of_isClosed_subset (isClosed_tsupport _) ht)
  have hn (x : M) (hx : x ∈ S) : ∀ᶠ y in 𝓝 x, 0 ≤ gain D F θ y := by
    by_cases hh : x ∈ tsupport θ
    · by_cases hA : x ∈ A
      · filter_upwards [hop.mem_nhds hA] with y hy
        by_cases hty : y ∈ tsupport θ
        · rw [gain_monotone D hF hχ hm hθ.smooth (heθ y hy) (hreg' _ hty)]
          exact mul_nonneg (hθ.bounds _).1 (hk' (ht hty)).2.2.2.1.le
        exact (gain_zero D F hty).ge
      have he' := hz x ⟨⟨ht hh,hx⟩,hA⟩
      exfalso
      apply (show x ∉ tsupport θ from notMem_tsupport_iff_eventuallyEq.mpr ?_) hh
      filter_upwards [he'] with y hy
      exact show ρ y * χ (F y) = 0 by rw [show χ (F y) = 0 from hy,mul_zero]
    filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hh] with y hy
    exact (gain_zero D F hy).ge
  have hl := hg.nonpos_on_residual hn hp
  rw [gain_monotone D hF hχ hm hθ.smooth (heθ p hpA) hr] at hl
  have hpθ : 0 < θ p := by
    rw [(heθ p hpA).eq_of_nhds,Function.comp_apply,h0]
    exact hposχ
  exact (mul_pos hpθ hpos).not_ge hl

end Diffuse

end JSPPenrose.BrayHalf

