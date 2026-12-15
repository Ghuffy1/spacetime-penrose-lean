import JSPPenrose.BrayHalfContact

/-! A positive exterior foliation excludes missing volume at every point
sufficiently far along the end. The comparison uses a single cutoff with
a plateau at infinity, and the Green test has compact support. -/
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

local instance BrayHalfTailGainMeas : MeasurableSpace M := borel M
local instance BrayHalfTailGainBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


theorem excludes_gain [SigmaCompactSpace M] (D : SmoothInitialData M)
    (c : SmoothCoordinateChart M) (hi : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F) (hθ : Cutoff Ω θ)
    (hr : regularOn F θ) (hc : tsupport θ ⊆ c.chart.source)
    (hn : ∀ x, 0 ≤ gain D F θ x)
    {p : M} (hp : 0 < gain D F θ p) : p ∉ residual D Ω (fun _ => 1) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨K,hK,hkp⟩ := exists_compact_mem_nhds p
  obtain ⟨ρ,hρ,hb,hs,he⟩ := bump hK (mem_interior_iff_mem_nhds.mpr hkp)
  let w := fun x => ρ x * gain D F θ x
  have hw : Controlled D Ω (fun _ => 1) w := by
    have hk : HasCompactSupport ρ := hK.of_isClosed_subset (isClosed_tsupport _) hs
    have hm : Continuous w := hρ.continuous.mul (gain_continuous D hF hθ.smooth hr)
    refine ⟨hm,hk.mul_right,1,fun f hf => ?_⟩
    rw [one_mul]
    refine le_trans ?_ (calibration D c hi hF hθ hr hc hf)
    let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
    have hint : Integrable (fun x => (1-f x)*w x) D.volume :=
      ((continuous_const.sub hf.smooth.continuous).mul hm).integrable_of_hasCompactSupport
        (show HasCompactSupport w from hk.mul_right).mul_left
    apply integral_mono hint (gain_integrable D hF hθ hr hf)
    intro x
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hf.bounds x).2)
    exact (mul_le_mul_of_nonneg_right (hb x).2 (hn x)).trans_eq (one_mul _)
  intro hs'
  have h := hs' w hw (fun x => mul_nonneg (hb x).1 (hn x))
  rw [show w p = gain D F θ p by unfold w; rw [he.eq_of_nhds,one_mul]] at h
  exact hp.not_ge h

theorem excludes_foliation [SigmaCompactSpace M] (D : SmoothInitialData M)
    (c : SmoothCoordinateChart M) (hi : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F)
    {a : ℝ} (ht : ∀ x, a ≤ F x →
      x ∈ Ω ∧ x ∈ c.chart.source ∧ mvfderiv (I:=𝓡∂ 3) F x ≠ 0 ∧ 0 < D.levelMeanCurvature F x)
    {p : M} (hp : a < F p) : p ∉ residual D Ω (fun _ => 1) := by
  let χ := fun t => Real.smoothTransition (t-a)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hm : Monotone χ := fun _ _ h => Real.smoothTransition.monotone (sub_le_sub h le_rfl)
  let θ := χ ∘ F
  have hs : tsupport θ ⊆ {x | a ≤ F x} := by
    apply closure_minimal _ (isClosed_le continuous_const hF.continuous)
    intro x hx
    by_contra hn
    exact hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (lt_of_not_ge hn).le))
  have hθ : Cutoff Ω θ := by
    refine ⟨hχ.comp_contMDiff hF,fun _ =>
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,fun x hx => ?_⟩
    exact image_eq_zero_of_notMem_tsupport (f:=θ) (fun h => hx (ht x (hs h)).1)
  have hr : regularOn F θ := fun x hx => (ht x (hs hx)).2.2.1
  apply excludes_gain D c hi hF hθ hr (fun x hx => (ht x (hs hx)).2.1)
  · intro x
    by_cases hx : x ∈ tsupport θ
    · rw [gain_monotone D hF hχ hm hθ.smooth EventuallyEq.rfl (hr _ hx)]
      exact mul_nonneg (hθ.bounds _).1 (ht x (hs hx)).2.2.2.le
    exact (gain_zero D F hx).ge
  rw [gain_monotone D hF hχ hm hθ.smooth EventuallyEq.rfl (ht p hp.le).2.2.1]
  exact mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr hp)) (ht _ hp.le).2.2.2

end Diffuse

end JSPPenrose.BrayHalf

