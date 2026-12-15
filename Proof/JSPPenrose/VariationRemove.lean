import JSPPenrose.VariationAway

/-! Eliminating a boundary residual by domination with one compact test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


def SmallEnd (φ : Slots d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ z : Ray d, z.base ∉ K → |φ (some z)| ≤ ε

omit [T2Space X] in
lemma smallEnd_of_compact {K : Set X} (hk : IsCompact K)
    (h : ∀ z : Ray d, z.base ∉ K → φ (some z) = 0) : SmallEnd φ := by
  intro ε hε
  exact ⟨K,hk,fun z hz => by rw [h z hz,abs_zero];exact hε.le⟩

lemma LocalPair.remove (h : LocalPair M φ g) (e : AsymptoticEnd X)
    (hs : SmallEnd φ) {t : X → ℝ} (j : LocalPair M (confSample d w f) t)
    (he : M.L (confSample d w f) = ∫ x, t x ∂d.volume)
    (hf : ZeroJet d f) (hw : ∀ x, 0 < w x) (hc : Continuous w)
    (hl : ∀ x ∈ (𝓡∂ 3).boundary X, 2 ≤ d.laplacian f x) :
    M.L φ = ∫ x, g x ∂d.volume := by
  obtain ⟨D,ho,hd,W,hW⟩ := hf.near_boundary hw hc hl
  obtain ⟨B,hB⟩ := h.bdd
  have hp : 0 ≤ B := (abs_nonneg _).trans (hB none)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have ht : Tendsto (fun ε : ℝ => ε * M.mass) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id.mul_const M.mass : Tendsto _ (𝓝 (0:ℝ)) _))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  obtain ⟨K,hk,hx⟩ := hs ε hε'
  let L := (K ∪ tsupport f) \ D
  have hL : IsCompact L := (hk.union hf.compact).diff ho
  have hi : L ⊆ (𝓡∂ 3).interior X := by
    intro x hy
    by_contra hn
    apply hy.2
    apply hd
    rwa [← (𝓡∂ 3).compl_interior]
  have hh (z : Ray d) (hz : z.base ∉ L) :
      |φ (some z)| ≤ (-B*W) * confSample d w f (some z) + ε := by
    by_cases hu : z.base ∈ D
    · rw [mul_assoc]
      have h₀ := mul_le_mul_of_nonpos_left (hW z hu) (neg_nonpos.mpr hp)
      linarith only [h₀,hB (some z),hε']
    have hv : z.base ∉ K ∪ tsupport f := fun t => hz ⟨t,hu⟩
    rw [confSample_zero d w z (fun t => hv (Or.inr t)),mul_zero,zero_add]
    exact hx z (fun t => hv (Or.inl t))
  simpa only [he,sub_self,mul_zero,zero_add] using h.compare j e hε'.le hL hi hh

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
