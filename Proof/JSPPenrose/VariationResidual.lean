import JSPPenrose.VariationMasked

/-! Control of a possible boundary or infinity contribution without countable additivity of the separating functional. -/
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


namespace LocalPair
variable (h : LocalPair M φ g) {k : X → ℝ} (l : LocalPair M ψ k)
include h l

lemma compare (e : AsymptoticEnd X) {C ε : ℝ} (he : 0 ≤ ε)
    {K : Set X} (hc : IsCompact K) (hi : K ⊆ (𝓡∂ 3).interior X)
    (hb : ∀ z : Ray d, z.base ∉ K → |φ (some z)| ≤ C * ψ (some z) + ε) :
    |M.L φ - ∫ x, g x ∂d.volume| ≤ C * (M.L ψ - ∫ x, k x ∂d.volume) + ε * M.mass := by
  obtain ⟨F,hf,hr,ho,ht⟩ := exhaust e d hc hi
  have hp := (h.converges hf hr ht).abs
  have hq := ((l.converges hf hr ht).const_mul C).add_const (ε * M.mass)
  refine le_of_tendsto_of_tendsto' hp hq fun n => ?_
  let v := φ - mask φ (F n)
  let u := ψ - mask ψ (F n)
  have H (i : Slots d) : |v i| ≤ C * u i + ε := by
    cases i with
    | none => simpa only [u,v,Pi.sub_apply,mask,h.none_zero,l.none_zero,
        sub_zero,abs_zero,mul_zero,zero_add] using he
    | some z =>
      simp only [u,v,Pi.sub_apply,mask,← one_sub_mul]
      by_cases hz : z.base ∈ K
      · simpa only [ho n _ hz,sub_self,zero_mul,abs_zero,mul_zero,zero_add] using he
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hr n z.base).2)]
      have hd := mul_le_mul_of_nonneg_left (hb z hz) (sub_nonneg.mpr (hr n z.base).2)
      linarith only [hd,mul_nonneg (hr n z.base).1 he]
  have hv : Bdd v := h.bdd_error (hf n)
  have hu : Bdd u := l.bdd_error (hf n)
  have hne : Bdd (-v) := by simpa using hv.smul (-1)
  have ha : Bdd (C • u + fun _ => ε) := (hu.smul C).add (constant ε)
  have h₁ := M.mono hv ha (fun i => (le_abs_self _).trans (H i))
  have h₂ := M.mono hne ha (fun i => (neg_le_abs _).trans (H i))
  rw [map_add,map_smul,smul_eq_mul,M.fixed] at h₁ h₂
  rw [map_neg] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

theorem transfer (e : AsymptoticEnd X) (hl : M.L ψ = ∫ x, k x ∂d.volume)
    {K : Set X} (hc : IsCompact K) (hi : K ⊆ (𝓡∂ 3).interior X) {C : ℝ}
    (hb : ∀ z : Ray d, z.base ∉ K → |φ (some z)| ≤ C * ψ (some z)) :
    M.L φ = ∫ x, g x ∂d.volume := by
  have hh := h.compare l e (le_refl 0) hc hi (C := C) (by simpa using hb)
  rw [hl,sub_self,mul_zero,zero_mul,add_zero,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh

omit l in
theorem vanishing (e : AsymptoticEnd X)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ K ⊆ (𝓡∂ 3).interior X ∧
      ∀ z : Ray d, z.base ∉ K → |φ (some z)| ≤ ε) :
    M.L φ = ∫ x, g x ∂d.volume := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have ht : Tendsto (fun ε : ℝ => ε * M.mass) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id.mul_const M.mass : Tendsto _ (𝓝 (0:ℝ)) _))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨K,hc,hi,hb⟩ := hv ε hε
  simpa only [zero_mul,zero_add] using
    h.compare h e (le_of_lt hε) hc hi (C := 0) (by simpa using hb)

end LocalPair
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
