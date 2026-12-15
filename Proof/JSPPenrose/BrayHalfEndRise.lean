import JSPPenrose.BrayHalfConvexity

/-! Smooth subharmonic end cutoffs with compactly supported Laplacian. -/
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

local instance BrayHalfEndRiseMeas : MeasurableSpace M := borel M
local instance BrayHalfEndRiseBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}

open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {u : ℕ → M → ℝ} {A V₀ : Set M}


theorem Equilibrium.rise_end (hf : Equilibrium D W c q f) (ho : IsOpen W)
    (he : EndOfHalf Ω c) (hq : 0 < q) (hW : W ⊆ Ω)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) : EndCutoff Ω (rise a ∘ f) := by
  have hs := (hf.rise_support ha.1).trans hW
  refine ⟨⟨hf.rise_smooth ho ha.1,fun x => ⟨rise_nonneg ha _,
    (rise_mono ha (hf.bounds x).2).trans_eq (rise_one ha)⟩,
    fun x hx => image_eq_zero_of_notMem_tsupport fun ht => hx (hs ht)⟩,hs,?_⟩
  intro δ hδ
  have hb : 0 < 1 - 2 * a := by linarith only [ha.2]
  obtain ⟨K,hK,h⟩ := hf.limit he hq
    (lt_min hb (mul_pos hδ (normalizer_pos ha)))
  refine ⟨K,hK,fun x hx hn => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (h x hx hn)
  rw [comp_apply,rise_linear ha ((sub_lt_sub_iff_left _).mp h₁)]
  have h₃ := (div_lt_iff₀ (normalizer_pos ha)).mpr h₂
  rw [← neg_sub (1:ℝ) (f x),neg_div]
  linarith only [h₃]

theorem Equilibrium.rise_compact [SigmaCompactSpace M] (hf : Equilibrium D W c q f)
    (ho : IsOpen W) (he : EndOfHalf Ω c) (hq : 0 < q) (hW : W ⊆ Ω)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) : HasCompactSupport (D.laplacian (rise a ∘ f)) := by
  obtain ⟨K,hK,h⟩ := hf.limit he hq (show 0 < 1 - 2*a by linarith only [ha.2])
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  have hx' := hW (hf.rise_support ha.1 (laplacian_support D _ (subset_closure hx)))
  exact hx ((hf.rise_lap ho ha x).2
    ((sub_lt_sub_iff_left _).mp (h x (subset_closure hx') hn)))

theorem Equilibrium.rise_subharmonic [SigmaCompactSpace M] (hf : Equilibrium D W c q f)
    (ho : IsOpen W) (he : EndOfHalf Ω c) (hq : 0 < q) (hW : W ⊆ Ω)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) : Subharmonic D (rise a ∘ f) := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  refine ⟨hf.rise_smooth ho ha.1,fun x => (hf.rise_lap ho ha x).1,?_⟩
  have hl : Continuous (D.laplacian (rise a ∘ f)) := continuous_iff_continuousAt.mpr
    fun x => (D.laplacian_smoothAt ((hf.rise_smooth ho ha.1).contMDiffAt (x:=x))).continuousAt
  exact hl.integrable_of_hasCompactSupport (hf.rise_compact ho he hq hW ha)

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

