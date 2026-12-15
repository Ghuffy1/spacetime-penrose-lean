import JSPPenrose.SignedLevelPullback
import JSPPenrose.SupportSignedLeaves

/-! Transfer of a regular level test from the altered exterior to an open sheet of the double. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}


open SmoothCoordinateChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {g₀ : N → ℝ}
    {e : SmoothCoordinateChart N} {q : N}

open Exterior RestCorrection
variable {altered aux : SmoothInitialData N}
    {s k b μ w a Δ δ : ℝ} {Ω L : Set M} {K H A F U C E : Set N}
    {π₀ : M → N}

theorem CommonPatch.test (B : CommonPatch data altered) (hp : p ∈ B.map.source)
    (hi : (𝓡∂ 3).IsInteriorPoint (B.map p)) (s : ℝ)
    (hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 g₀ (B.map p)) (hr : mvfderiv (I:=𝓡∂ 3) g₀ (B.map p) ≠ 0)
    (hm : SameNear altered base (B.map p)) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (g₀ ∘ B.map) p ∧
    mvfderiv (I:=𝓡∂ 3) (g₀ ∘ B.map) p ≠ 0 ∧
    signedLevel data s (g₀ ∘ B.map) p = signedLevel base s g₀ (B.map p) := by
  have h₁ := mem_interiorSmoothCoordinateChart_source hi
  have h₂ := B.map.map_source hp
  have hf := hg.comp p ((B.smooth.contMDiffAt (B.map.open_source.mem_nhds hp)).of_le (by simp))
  have hfg : (g₀ ∘ B.map) ∘ B.map.symm =ᶠ[𝓝 (B.map p)] g₀ := by
    filter_upwards [B.map.open_target.eventually_mem h₂] with z hz
    exact congrArg g₀ (B.map.right_inv hz)
  have ht := B.level (f:=g₀ ∘ B.map) (g₀:=g₀) s h₂ h₁ (by rwa [B.map.left_inv hp]) hg hfg
  rw [B.map.left_inv hp] at ht
  exact ⟨hf,ht.2.mpr hr,ht.1.trans (signedLevel_local s h₁ hg hm)⟩

theorem CommonPatch.pull_leaves (B : CommonPatch data altered)
    (hs : Ω ⊆ B.map.source)
    (hπ : Continuous π₀) (hmap : ∀ p ∈ Ω, π₀ p = B.map p)
    (ht : ∀ p ∈ Ω, π₀ p ∈ U) (hi : ∀ p ∈ Ω, (𝓡∂ 3).IsInteriorPoint (π₀ p))
    (h : SignedLeaves base s k Δ U C) (hm : ∀ z ∈ C, SameNear altered base z) :
    SignedLeaves data s k Δ Ω (π₀ ⁻¹' C) := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r ∘ π₀,hr.comp hπ.continuousOn (fun _ hq => hq),?_⟩
  intro p hp
  have hx : B.map p ∈ U ∩ C := by rw [← hmap p hp.1]; exact ⟨ht p hp.1,hp.2⟩
  obtain ⟨g,hg,hv,he,ho⟩ := h _ hx
  obtain ⟨hf,hr',hh⟩ := B.test (hs hp.1) (by rw [← hmap p hp.1]; exact hi p hp.1)
    s hg hv (hm _ hx.2)
  refine ⟨g ∘ B.map,hf,hr',?_,?_⟩
  · change signedLevel data s (g ∘ B.map) p ∈ Icc (k-Δ/4) (Δ/4)
    rw [hh]
    exact he
  filter_upwards [(B.map.continuousAt (hs hp.1)).eventually ho] with z hz hz'
  have hzU := ht z hz'
  rw [hmap z hz'] at hzU
  simp only [mem_preimage,Function.comp_apply,hmap z hz',hmap p hp.1]
  exact hz hzU

end JSPPenrose.FixedProfileJet.ExhaustionData
