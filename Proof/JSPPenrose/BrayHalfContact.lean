import JSPPenrose.BrayHalfResidual
import JSPPenrose.IntrinsicGeneratorComposition
import JSPPenrose.LevelExpansionShift

/-! Calibration at a smooth test level and localization away from the missing volume. -/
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


omit [T2Space M] in
theorem mean_continuous (D : SmoothInitialData M)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F) {x : M}
    (hr : mvfderiv (I:=𝓡∂ 3) F x ≠ 0) : ContinuousAt (D.levelMeanCurvature F) x := by
  have h := (D.joint_levelMeanCurvature_smoothAt F (fun _ => 1) hF contMDiff_const hr).comp
    x (contMDiffAt_const.prodMk contMDiffAt_id)
  have he : (D.levelMeanCurvature F) =
      ((fun p : ℝ × M => D.levelMeanCurvature (fun y => F y - p.1 * 1) p.2) ∘
        Prod.mk (0 : ℝ)) := by
    funext y
    simp only [Function.comp_apply,zero_mul,sub_zero]
  rw [he]
  exact h.continuousAt

theorem gain_monotone (D : SmoothInitialData M)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hm : Monotone χ)
    (hθ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ) {x : M}
    (he : θ =ᶠ[𝓝 x] χ ∘ F) (hr : mvfderiv (I:=𝓡∂ 3) F x ≠ 0) :
    gain D F θ x = θ x * D.levelMeanCurvature F x := by
  have h : mvfderiv (I:=𝓡∂ 3) θ x (D.unitGradient F x) = speed D θ x := by
    rw [← D.gradient_pairing,speed,D.gradient_eq_of_eventuallyEq he,
      D.gradient_smooth_scalar_comp hχ hF,D.tangentNorm_smul,abs_of_nonneg hm.deriv_nonneg,
      map_smul,smul_apply,smul_eq_mul,D.gradient_pairing,D.unitGradient_derivative hr]
  rw [gain_value D (hF _) (hθ _) hr,h]
  ring

theorem bump [SigmaCompactSpace M] {p : M} {K : Set M}
    (hk : IsCompact K) (hp : p ∈ interior K) :
    ∃ ρ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ρ ∧
      (∀ x, ρ x ∈ Icc (0:ℝ) 1) ∧ tsupport ρ ⊆ K ∧ ρ =ᶠ[𝓝 p] fun _ => 1 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨ρ,hρ,hz,hr⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    (isClosed_singleton (x:=p)) (singleton_subset_iff.mpr hp) (n := (⊤ : ℕ∞))
  refine ⟨ρ,ρ.property,hr,closure_minimal ?_ hk.isClosed,?_⟩
  · exact fun x hx => by by_contra hn; exact hx (hz x hn)
  rw [nhdsSet_singleton] at hρ
  exact hρ

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem select_cut {K : Set M} (hk : IsCompact K)
    (hF : Continuous F) (hneg : ∀ x ∈ K, F x < 0) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Monotone χ ∧
      (∀ t, χ t ∈ Icc (0:ℝ) 1) ∧ 0 < χ 0 ∧
      ∀ x ∈ K, χ ∘ F =ᶠ[𝓝 x] fun _ => 0 := by
  have ha : ∃ a : ℝ, a < 0 ∧ ∀ x ∈ K, F x < a := by
    by_cases hn : K.Nonempty
    · obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn hn hF.continuousOn
      obtain ⟨a,hl,ha⟩ := exists_between (hneg x hx)
      exact ⟨a,ha,fun y hy => (hmax hy).trans_lt hl⟩
    exact ⟨-1,by norm_num,fun x hx => False.elim (hn ⟨x,hx⟩)⟩
  obtain ⟨a,ha,hlt⟩ := ha
  let χ := fun t => Real.smoothTransition (t-a)
  refine ⟨χ,Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const),
    fun _ _ ht => Real.smoothTransition.monotone (sub_le_sub ht le_rfl),
    fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    Real.smoothTransition.pos_of_pos (sub_pos.mpr ha),fun x hx => ?_⟩
  filter_upwards [(isOpen_lt hF continuous_const).mem_nhds (hlt x hx)] with y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hy))

theorem controlled_gain (D : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (hi : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F) (hθ : Cutoff Ω θ)
    (hr : regularOn F θ) (hc : tsupport θ ⊆ c.chart.source) (hk : HasCompactSupport θ) :
    Controlled D Ω (fun _ => 1) (gain D F θ) := by
  refine ⟨gain_continuous D hF hθ.smooth hr,gain_compact D F hk,1,fun f hf => ?_⟩
  rw [one_mul]
  exact calibration D c hi hF hθ hr hc hf

end Diffuse

end JSPPenrose.BrayHalf

