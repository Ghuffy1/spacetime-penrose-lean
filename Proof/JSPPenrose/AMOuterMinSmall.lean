import JSPPenrose.AMOuterMinEstimate

/-! Choosing the inner and shell errors in the fidelity estimate. -/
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

theorem Optimal.approx (h : Optimal D E) (hs : IsCompact S) (hε : 0 < ε) :
    ∃ a, SmoothUnit a ∧ errorL1 D E S a < ε := by
  obtain ⟨_,f,_,hf,hL,_⟩ := h
  obtain ⟨i,hi⟩ := ((hL S hs).eventually (gt_mem_nhds hε)).exists
  exact ⟨_,hf i,hi⟩

theorem small_scale (hε : 0 < ε) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, t ∈ Icc 0 r → t*C ≤ ε := by
  have hp : 0 < |C|+1 := by positivity
  refine ⟨ε / (|C|+1),by positivity,?_⟩
  intro t ht
  exact (mul_le_mul_of_nonneg_left ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    ht.1).trans ((le_div_iff₀ hp).mp ht.2)

theorem Window.parameters (hw : Window D S K ψ C) (hE : Optimal D E) (hε : 0 < ε)
    (hδ : 0 < δ) (hB : 0 < B) (a : M → ℝ) (ha : errorL1 D E S a < ε/8) :
    ∃ b, SmoothUnit b ∧ ∃ L > (0:ℝ), ∃ β > (0:ℝ), ∃ η > (0:ℝ),
      ∀ (u : M → ℝ) (α m ν : ℝ), α ≤ η →
        Trial D S ψ a b u δ L α β m ν B → errorL1 D E K (ramp α ∘ u) ≤ ε := by
  let ζ := δ * ε / 4
  have hζ : 0 < ζ := by unfold ζ; positivity
  obtain ⟨β,hβ,h₁⟩ := small_scale hζ (D.volume.real S)
  let L := 2 / β
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨r,hr,h₂⟩ := small_scale hζ (6*L*C ^ 2)
  obtain ⟨b,hb,hb'⟩ := hE.approx hw.compact hr
  refine ⟨b,hb,L,hL,β,hβ,β/B,by positivity,?_⟩
  intro u α m ν hα h
  have hη : B*α ≤ β := by rw [mul_comm]; exact (le_div_iff₀ hB).mp hα
  have h₃ := h₁ (B*α) ⟨mul_nonneg hB.le h.scale.le,hη⟩
  have h₄ := h₁ β ⟨hβ.le,le_rfl⟩
  have h₅ := h₂ _ ⟨errorL1_nonneg D E S b,hb'.le⟩
  have he := h.estimate hw hE
  rw [show 2 / L = β by unfold L; field_simp] at he
  unfold ζ at h₃ h₄ h₅
  apply le_of_mul_le_mul_left _ hδ
  linarith only [he,h₃,h₄,h₅,mul_le_mul_of_nonneg_left ha.le hδ.le,mul_pos hδ hε]

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
