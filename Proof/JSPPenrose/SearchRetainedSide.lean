import JSPPenrose.SearchCollarSide

/-! Across the positive edge of the retained comparison set, the enlarged original region covers a neighborhood. Outside the fixed band the retained set also covers a neighborhood. -/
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

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}

variable [CompactSpace S]

open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

variable {R δ : ℝ}

omit [CompactSpace S] in
theorem FaceTube.extend_mono (T : FaceTube X) (A : Set M) (hd : d ≤ W) :
    T.extendRegion A d ⊆ T.extendRegion A W :=
  union_subset_union (Subset.refl _) (image_mono (prod_mono (Icc_subset_Icc_right hd) (Subset.refl _)))

omit [CompactSpace S] in
theorem FaceTube.Represents.sheet_outside (h : T.Represents A)
    (hW : 0 ≤ W) (hw : W < T.width) (hp : p ∈ T.sheet A P) (hn : p ∉ T.band P W) :
    p ∉ T.extendRegion A W := by
  have hx (hT : p ∈ T.chart.target) (ht : (T.chart.symm p).1 ≤ W) : False :=
    hn ⟨hT,((h.sheet_iff hT).mp hp).le,ht⟩
  rintro (ha|⟨z,hz,hzp⟩)
  · have ht := (hp.resolve_left (fun hc => hc ha)).1
    exact hx ht (((h.side p ht).mp ha).trans hW)
  have hs := FaceTube.rim_source hw hz
  apply hx (hzp ▸ T.chart.map_source hs)
  rw [← hzp,T.chart.left_inv hs]
  exact hz.1.2

variable [T2Space M]

theorem FaceTube.retained_near (hA : IsCompact A)
    (hd : d ≤ W) (hw : W < T.width) (hp : p ∉ T.extendRegion A W) :
    T.retained A d ∈ 𝓝 p := by
  have he := (FaceTube.extend_compact hw hA).isClosed.isOpen_compl.mem_nhds hp
  exact mem_of_superset he (compl_subset_compl.mpr
    (interior_subset.trans (T.extend_mono A hd)))

omit [T2Space M] in
theorem SignedInsertion.on_retained [Fact (-R < R)] {hR : R < T.width}
    (h : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result)
    (ht : T.Represents A) (hp : p ∈ T.retained A d) : SameNear result data p := by
  by_cases hh : p ∈ T.chart.target
  · exact h.unchanged p ((ht.retained_iff h.narrow.1 hh).mp hp)
  exact h.insertion.outside p fun he =>
    hh (((mem_openStrip_iff T.chart T.width r T.source (h.size.2.trans hR).le p).mp he).1)

end JSPPenrose.FixedProfileJet.ExhaustionData
