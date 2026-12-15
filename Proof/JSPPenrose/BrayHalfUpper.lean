import JSPPenrose.BrayHalfTerminal

/-! The pointwise Dirichlet density of a smooth function controls truncations on lines. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

open scoped ContDiff

variable {P : Profile} {g : SpatialPoint → ℝ} {t C : ℝ}

theorem upper_energy_of_smooth (hp : ContDiff ℝ ∞ P) (hn : ∀ z, 0 ≤ g z)
    (he : ∀ z, P z < t → ‖fderiv ℝ P z‖^2 ≤ g z) :
    UpperEnergy (fun z => min t (P z)) g := by
  intro γ hγ
  filter_upwards [hγ.lipschitzWith.ae_differentiableAt_real] with s hs
  by_cases h : P (γ s) < t
  · have hh : (fun z => min t (P z)) ∘ γ =ᶠ[𝓝 s] P ∘ γ := by
      filter_upwards [(hp.continuous.comp hγ.continuous).continuousAt.eventually
        (gt_mem_nhds h)] with x hx
      exact min_eq_right (le_of_lt hx)
    rw [hh.deriv_eq,fderiv_comp_deriv s (hp.differentiable (by simp) _) hs]
    refine le_trans ?_ (he _ h)
    rw [← sq_abs,← Real.norm_eq_abs]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine ((fderiv ℝ P _).le_opNorm _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_deriv_le_of_lipschitz hγ.lipschitzWith)
  have hm : IsLocalMax ((fun z => min t (P z)) ∘ γ) s := by
    apply Eventually.of_forall
    intro x
    exact (min_le_left t (P (γ x))).trans_eq (min_eq_left (not_lt.mp h)).symm
  rw [hm.deriv_eq_zero]
  simpa using hn (γ s)

theorem potential_of_smooth (hp : ContDiff ℝ ∞ P) (hb : ∀ z, P z ∈ Icc (0:ℝ) 1)
    (hdec : Tendsto P (cocompact SpatialPoint) (𝓝 0))
    (hgrad : ∃ K : ℝ, ∀ z, ‖fderiv ℝ P z‖ ≤ K)
    (he : ∀ t ∈ Ioc (0:ℝ) 1, ∃ g : SpatialPoint → ℝ, Integrable g ∧ (∀ z, 0 ≤ g z) ∧
      (∀ z, P z < t → ‖fderiv ℝ P z‖^2 ≤ g z) ∧ (∫ z, g z) ≤ 4*Real.pi*C*t) :
    ∃ L : ℝ≥0, Potential C L P := by
  obtain ⟨K,hK⟩ := hgrad
  let L : ℝ≥0 := ⟨K,(norm_nonneg _).trans (hK 0)⟩
  have hL : LipschitzWith L P :=
    lipschitzWith_of_nnNorm_fderiv_le (hp.differentiable (by simp))
      (fun z => NNReal.coe_le_coe.mp (hK z))
  refine ⟨L,hL,hb,?_,?_⟩
  · intro γ hγ
    exact hdec.comp (hγ.isClosedEmbedding.tendsto_cocompact.mono_left atTop_le_cocompact)
  intro t ht
  obtain ⟨g,hi,hn,hg,h⟩ := he t ht
  exact ⟨g,hi,hn,upper_energy_of_smooth hp hn hg,h⟩

end JSPPenrose.BrayHalf

