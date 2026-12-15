import JSPPenrose.SearchStripBound
import JSPPenrose.NegativeCollarExpansion
import JSPPenrose.SurfaceEndDirection

/-! On any smooth oriented patch of a signed frontier the shifted expansion is zero. A positive normal velocity exits the region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

structure SearchFace (N : Y.UnitNormalField (data.traceShift σ k)) (H : Set M) : Prop where
  frontier : ∀ z, Y.map z ∈ _root_.frontier (supportRegion data σ.factor k H)
  defining : ∀ z, ∃ g : M → ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g (Y.map z) ∧
    mvfderiv (I:=𝓡∂ 3) g (Y.map z) ≠ 0 ∧ g (Y.map z) = 0 ∧
    (∀ᶠ p in 𝓝 (Y.map z), p ∈ supportRegion data σ.factor k H ↔ g p ≤ 0) ∧
    ∀ᶠ y in 𝓝 z, data.unitGradient g (Y.map y) = N.value y

theorem SearchFace.exits (h : SearchFace N H) (z : S) {v : ℝ} (hv : 0 < v)
    {γ : ℝ → M} (h₀ : γ 0 = Y.map z)
    (hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v • N.value z))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), γ t ∉ supportRegion data σ.factor k H := by
  obtain ⟨g,hg,hg',hz,he,hn⟩ := h.defining z
  have ht := hasDerivAt_scalar_on_curve g γ 0
    (by rw [h₀]; exact hg.mdifferentiableAt (by simp)) (v • N.value z) hd
  have hp : 0 < mvfderiv (I:=𝓡∂ 3) g (γ 0) (v • N.value z) := by
    rw [h₀,map_smul,smul_eq_mul,← hn.self_of_nhds]
    exact mul_pos hv (data.unitGradient_derivative_pos hg')
  have ha := eventually_pos_of_hasDerivAt_pos ht (by simpa only [Function.comp_apply,h₀] using hz) hp
  have hn' : ∀ᶠ p in 𝓝 (γ 0), p ∈ supportRegion data σ.factor k H ↔ g p ≤ 0 := h₀.symm ▸ he
  filter_upwards [ha,(hd.continuousAt.eventually hn').filter_mono nhdsWithin_le_nhds]
    with t hh hm
  exact fun hc => hh.not_ge (hm.mp hc)

theorem SearchFace.marginal [T2Space M] (h : SearchFace N H)
    (hs : SignedSearch data B σ k μ H) (z : S) : N.nullExpansion .future z = 0 := by
  obtain ⟨g,hg,hg',hz,he,hn⟩ := h.defining z
  have hi := hs.classical (h.frontier z) (hg.of_le (by norm_num)) hg' (by rwa [hz])
  have hn' : ∀ᶠ y in 𝓝 z, (data.traceShift σ k).unitGradient g (Y.map y) = N.value y := hn
  rw [N.nullExpansion_eq_levelExpansion g z hg hg' hn' .future]
  change lev (data.traceShift σ k) .future g _ = _
  rw [shifted_level data σ k hg',hi,sub_self]

end JSPPenrose.FixedProfileJet.ExhaustionData
