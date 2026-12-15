import JSPPenrose.BrayHalfNormalizeCut

/-! Approximation by bounded affine data, both for arbitrary finite-energy cuts and
for compact variations of an unbounded datum. -/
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

local instance BrayHalfTrimMeas : MeasurableSpace M := borel M
local instance BrayHalfTrimBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


theorem energy_trim (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (he : FiniteEnergy D f)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    energy D (trim a ∘ f) ≤ ((normalizer a)⁻¹ ^ 2)^2 * energy D f := by
  have h : Continuous (fun x => speed D (trim a ∘ f) x ^ 2) :=
    (D.defining_gradient_norm_continuous _ ((trim_smooth a).contMDiff.comp hf)).pow 2
  have h₁ (x : M) : speed D (trim a ∘ f) x ^ 2 ≤
      ((normalizer a)⁻¹ ^ 2)^2 * speed D f x ^ 2 := by
    unfold speed
    rw [D.gradient_smooth_scalar_comp (trim_smooth a) hf,D.tangentNorm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (trim_bound ha _) _) (sq_nonneg _)
  have hi : Integrable (fun x => ((normalizer a)⁻¹ ^ 2)^2 * speed D f x ^ 2) D.volume :=
    Integrable.const_mul he _
  have ht : FiniteEnergy D (trim a ∘ f) := by
    apply hi.mono' h.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h₁ x
  unfold energy
  rw [← integral_const_mul]
  exact integral_mono ht hi h₁

theorem select_trim (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (he : FiniteEnergy D f)
    (hδ : 0 < δ) :
    ∃ a ∈ Ioo (0:ℝ) (1/2), energy D (trim a ∘ f) < energy D f + δ := by
  have he' := (trim_limit (energy D f)).eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))
  have hb : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo (0:ℝ) (1/2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨a,ha,hlt⟩ := (hb.and he').exists
  exact ⟨a,ha,(energy_trim D hf he ha).trans_lt hlt⟩

theorem bounded_near (h : ∃ f, Datum W f) (ho : IsOpen W)
    (D : SmoothInitialData M) (hδ : 0 < δ) :
    ∃ g, Datum W g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ energy D g < minimum D W + δ := by
  obtain ⟨f,hf,h₁⟩ := minimum_near h D (half_pos hδ)
  obtain ⟨a,ha,h₂⟩ := select_trim D hf.smooth (hf.finite ho D) (half_pos hδ)
  exact ⟨trim a ∘ f,hf.comp (trim_smooth a) (trim_zero ha) (trim_one ha),
    fun _ => trim_bounds ha _,by linarith only [h₁,h₂]⟩

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem trim_datum (hf : EndCutoff Ω f) (ha : a ∈ Ioo (0:ℝ) (1/2))
    (ht : 0 < t) (hta : t < a) :
    Datum {x | t < f x} (trim a ∘ f) := by
  have hsub : {x | t < f x} ⊆ Ω := by
    intro x hx
    by_contra hn
    exact ht.not_ge ((le_of_lt hx).trans (hf.zero _ hn).le)
  refine ⟨(trim_smooth a).contMDiff.comp hf.smooth,?_,?_⟩
  · refine (closure_minimal (t:={x | a ≤ f x}) ?_
      (isClosed_le continuous_const hf.smooth.continuous)).trans (fun _ hx => hta.trans_le hx)
    intro x hx
    by_contra hn
    have hl : f x ≤ a := le_of_not_ge hn
    exact hx (by rw [comp_apply,trim,rise_low ha.1 hl,sub_zero,rise_one ha,sub_self])
  obtain ⟨ε,hε,h₁⟩ := trim_near_one ha
  obtain ⟨K,hK,h₂⟩ := hf.limit _ hε
  exact ⟨K,hK,fun x hx hn => h₁ _ (h₂ x (closure_mono hsub hx) hn) (hf.bounds x).2⟩

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

