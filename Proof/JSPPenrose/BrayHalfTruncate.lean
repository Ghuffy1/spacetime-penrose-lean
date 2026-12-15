import JSPPenrose.BrayHalfSubharmonic

/-! Smooth tests for the energy below a potential level. -/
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

local instance BrayHalfTruncateMeas : MeasurableSpace M := borel M
local instance BrayHalfTruncateBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


open SmoothPositivePartApproximation

variable {a t : ℝ}

def capTest (a t s : ℝ) : ℝ := approximation a a s - approximation t a s
def capSlope (a t s : ℝ) : ℝ := slope a a s - slope t a s

theorem cap_smooth (a t : ℝ) : ContDiff ℝ ∞ (capTest a t) :=
  (approximation_contDiff a a).sub (approximation_contDiff t a)

theorem cap_deriv (a t : ℝ) : deriv (capTest a t) = capSlope a t := by
  ext s
  exact ((approximation_hasDerivAt a a s).sub (approximation_hasDerivAt t a s)).deriv

theorem cap_low (ha : 0 < a) (hat : a ≤ t) {s : ℝ} (hs : s ≤ a) :
    capTest a t s = 0 := by
  rw [capTest,approximation_zero_of_le ha hs,approximation_zero_of_le ha (hs.trans hat),sub_zero]

theorem capSlope_nonneg (ha : 0 < a) (hat : a ≤ t) (s : ℝ) :
    0 ≤ capSlope a t s :=
  sub_nonneg.mpr (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left hat s) ha.le))

theorem capSlope_one (ha : 0 < a) {s : ℝ} (h : a+a ≤ s) (ht : s ≤ t) :
    capSlope a t s = 1 := by
  rw [capSlope,slope_one_of_add_le ha h,slope_zero_of_le ha ht,sub_zero]

theorem cap_bound (ha : 0 < a) (hat : a ≤ t) (s : ℝ) : capTest a t s ∈ Icc (0:ℝ) t := by
  constructor
  · by_cases hs : s ≤ a
    · exact (cap_low ha hat hs).ge
    have hm : Monotone (capTest a t) := monotone_of_deriv_nonneg
      ((cap_smooth a t).differentiable (by simp)) (by rw [cap_deriv]; exact capSlope_nonneg ha hat)
    exact (cap_low ha hat (le_refl a)).ge.trans (hm (le_of_not_ge hs))
  have h₁ := approximation_le_positivePart (level:=a) ha s
  have h₂ := positivePart_sub_width_le_approximation (level:=t) ha s
  have h₃ := approximation_nonneg (level:=t) ha s
  rw [capTest]
  rcases le_total s a with hs|hs
  · rw [max_eq_right (sub_nonpos.mpr hs)] at h₁
    linarith only [ha,hat,h₁,h₃]
  rw [max_eq_left (sub_nonneg.mpr hs)] at h₁
  linarith only [h₁,h₂,le_max_left (s-t) (0:ℝ)]

/-- A smooth function that vanishes on a neighborhood of the other half
and approaches one at the selected end. -/
structure EndCutoff (Ω : Set M) (f : M → ℝ) : Prop extends Cutoff Ω f where
  inside : tsupport f ⊆ Ω
  limit : ∀ a : ℝ, 0 < a → ∃ K : Set M, IsCompact K ∧
    ∀ x ∈ closure Ω, x ∉ K → 1 - f x ≤ a

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem EndCutoff.difference (hf : EndCutoff Ω f) (hg : EndCutoff Ω θ) :
    Tendsto (fun x => f x - θ x) (cocompact M) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK,h₁⟩ := hf.limit _ (half_pos hε)
  obtain ⟨L,hL,h₂⟩ := hg.limit _ (half_pos hε)
  filter_upwards [(hK.union hL).compl_mem_cocompact] with x hx
  rw [dist_zero_right,Real.norm_eq_abs,abs_lt]
  by_cases h : x ∈ closure Ω
  · constructor
    · linarith only [hε,h₁ x h (fun he => hx (Or.inl he)),(hg.bounds x).2]
    linarith only [hε,h₂ x h (fun he => hx (Or.inr he)),(hf.bounds x).2]
  have hn : x ∉ Ω := fun hm => h (subset_closure hm)
  rw [hf.zero _ hn,hg.zero _ hn,sub_zero]
  exact ⟨neg_neg_of_pos hε,hε⟩

theorem EndCutoff.padding [SigmaCompactSpace M] (hf : EndCutoff Ω f) (ho : IsOpen Ω) :
    ∃ η : M → ℝ, Cutoff Ω η ∧ ∀ x ∈ tsupport f, η =ᶠ[𝓝 x] fun _ => 1 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨η,hη,hz,hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    (isClosed_tsupport f) (hf.inside.trans ho.interior_eq.ge) (n:=(⊤ : ℕ∞))
  exact ⟨η,⟨η.property,hb,hz⟩,fun _ hx => hη.filter_mono (nhds_le_nhdsSet hx)⟩
end Diffuse

end JSPPenrose.BrayHalf

