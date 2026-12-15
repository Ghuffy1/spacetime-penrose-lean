import JSPPenrose.SmoothWindowRegularize

/-! Smooth compact sublevel between a compact obstacle and an open set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


open Function SmoothInitialData
namespace SmoothWindow
variable [SigmaCompactSpace M] {c : SmoothCoordinateChart M} {g : M → ℝ}


structure Cut (f : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f
  compact : IsCompact {p | f p ≤ 0}
  interior : ∀ p, f p = 0 → (𝓡∂ 3).IsInteriorPoint p
  regular : ∀ p, f p = 0 → mvfderiv (I:=𝓡∂ 3) f p ≠ 0

theorem between (data : SmoothInitialData M) (hc : IsCompact K)
    (ho : IsOpen U) (hs : K ⊆ U) (hi : U \ K ⊆ (𝓡∂ 3).interior M) :
    ∃ f : M → ℝ, Cut f ∧ K ⊆ {p | f p < 0} ∧ {p | f p ≤ 0} ⊆ U := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨A,hA,hk,ha⟩ := exists_compact_between hc ho hs
  obtain ⟨ρ,hρ,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hc.isClosed (show K ⊆ interior (interior A) by rwa [interior_interior]) (n := (⊤ : ℕ∞))
  let f : M → ℝ := fun p => 1 - 2 * ρ p
  let V := interior A \ K
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f :=
    contMDiff_const.sub (contMDiff_const.mul ρ.property)
  have hneg (p : M) (hp : p ∈ K) : f p < 0 := by
    unfold f
    rw [hρ.self_of_nhdsSet _ hp]
    norm_num
  have hpos (p : M) (hp : p ∉ interior A) : 0 < f p := by simp [f,hz _ hp]
  have hv : V ⊆ A ∩ (𝓡∂ 3).interior M := fun _ hp =>
    ⟨interior_subset hp.1,hi ⟨ha (interior_subset hp.1),hp.2⟩⟩
  obtain ⟨g,hg,he,hr⟩ := regularize data hf hA (isOpen_interior.sdiff hc.isClosed) hv (by
    intro p hp
    change f p = 0 at hp
    exact ⟨Classical.byContradiction fun hn => (hpos p hn).ne hp.symm,
      fun hk => (hneg p hk).ne hp⟩)
  have hn : K ⊆ {p | g p < 0} := fun p hp =>
    (he (show p ∉ V from fun h => h.2 hp)).trans_lt (hneg p hp)
  have hm : {p | g p ≤ 0} ⊆ A := by
    intro p hp
    change g p ≤ 0 at hp
    by_contra hab
    have hi' : p ∉ interior A := fun h => hab (interior_subset h)
    exact hp.not_gt ((hpos p hi').trans_eq (he (show p ∉ V from fun h => hi' h.1)).symm)
  refine ⟨g,⟨hg,hA.of_isClosed_subset (isClosed_le hg.continuous continuous_const) hm,?_,hr⟩,
    hn,hm.trans ha⟩
  intro p hp
  exact hi ⟨ha (hm hp.le),fun hk => (show g p < 0 from hn hk).ne hp⟩

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
