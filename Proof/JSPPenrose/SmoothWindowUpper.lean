import JSPPenrose.SmoothWindowFace

/-! Smooth competitors can be tested with their own local defining functions. -/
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
variable {c : SmoothCoordinateChart M} {g : M → ℝ}

variable {u v j : M → ℝ}


def Upper (data : SmoothInitialData M) (σ : HorizonSign) (u : M → ℝ) (A : Set M) : Prop :=
  ∀ p ∈ frontier A, ∃ f : M → ℝ,
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f p ∧ mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧ f p = 0 ∧
      (∀ᶠ q in 𝓝 p, q ∈ A ↔ f q ≤ 0) ∧ lev data σ f p ≤ u p

omit [T2Space M] in
theorem Upper.boundAt (h : Upper data σ u A) (hp : p ∈ frontier A) (hu : u p ≤ k) :
    BoundAt data σ.factor k A p := by
  obtain ⟨f,hf,hd,hz,he,hl⟩ := h p hp
  exact boundAt_of_sublevel (hf.of_le (by simp)) hd
    (he.mono fun _ h hq => h.mpr (hq.trans_eq hz)) (hl.trans hu)

omit [T2Space M] in
theorem Upper.expansion (h : Upper data σ u A) (hu : ∀ p ∈ frontier A, u p ≤ k) :
    ExpansionBound data σ.factor k A :=
  expansion_of_frontier fun p _ hp => h.boundAt hp (hu p hp)

theorem region_upper (h : SmoothRegionFor B σ H A)
    (hb : ExpansionBound data σ.factor k A) (hu : ∀ p ∈ A, k ≤ u p) :
    Upper data σ u A := by
  intro p hp
  have hp' := h.compact.isClosed.frontier_subset hp
  have hi : ∀ p ∈ frontier A, (𝓡∂ 3).IsInteriorPoint p := by
    intro z hz
    apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    intro hm
    exact (assigned_cover σ B hm).elim (fun h' => hz.2 (h.contains h'))
      (Set.disjoint_left.mp h.avoids (h.compact.isClosed.frontier_subset hz))
  rcases h.surface with he|⟨hr,S,ts,cs,ms,ks,hs,ns,Y,he⟩
  · simp [he] at hp
  have hi' : ∀ z, (𝓡∂ 3).IsInteriorPoint (Y.map z) :=
    fun z => hi _ (he.symm ▸ mem_range_self z)
  obtain ⟨z,rfl⟩ := he.subset hp
  have hh := Y.outwardDefiningFunction_spec _ hr he hi' z
  obtain ⟨hf,hd,_,hz⟩ := hh.self_of_nhds
  have hz' := hz.mp (mem_range_self z)
  refine ⟨Y.outwardDefiningFunction _ hr he hi' z,hf,hd,hz',hh.mono (fun _ h => h.2.2.1),?_⟩
  refine le_trans ?_ (hu _ hp')
  refine hb.maximum (hi' z) hp' (hf.of_le (by norm_num)) hd ?_
  exact eventually_nhdsWithin_iff.mpr (hh.mono fun _ h ha => (h.2.2.1.mp ha).trans_eq hz'.symm)

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
