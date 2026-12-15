import JSPPenrose.SearchExtendedRegion

/-! Support bound on the original search region enlarged up to the rim selected after the fixed band. -/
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

omit [CompactSpace S] in
theorem FaceTube.Represents.extend_expansion (h : T.Represents A)
    (hd : 0 < d) (hw : d < T.width)
    (hA : ExpansionBound data s k A)
    (ht : ∀ p ∈ T.chart.target, (T.chart.symm p).1 ∈ Icc (0:ℝ) d →
      signedLevel data s (collarTime T.chart) p ≤ k ∧
      mvfderiv (I:=𝓡∂ 3) (collarTime T.chart) p ≠ 0) :
    ExpansionBound data s k (T.extendRegion A d) := by
  apply expansion_of_frontier
  intro p hp _
  by_cases ha : p ∈ A
  · exact (hA.point ha).enlarge (Eventually.of_forall fun _ => Or.inl)
  obtain ⟨z,hz,rfl⟩ := hp.resolve_left ha
  have hs := FaceTube.rim_source hw hz
  have htgt := T.chart.map_source hs
  have hz' : (T.chart.symm (T.chart z)).1 ∈ Icc (0:ℝ) d := by
    rw [T.chart.left_inv hs]
    exact hz.1
  obtain ⟨he,hr⟩ := ht _ htgt hz'
  refine boundAt_of_sublevel ((collarTime_smooth T.chart T.backward).contMDiffAt
    (T.chart.open_target.mem_nhds htgt) |>.of_le (by simp)) hr ?_ he
  filter_upwards [T.chart.open_target.eventually_mem htgt] with q hq hh
  exact (h.extend_iff hd.le hq).mpr (le_trans hh hz'.2)

variable [T2Space M]

theorem SignedInsertion.adjoined {R δ : ℝ} [Fact (-R < R)] {hR : R < T.width}
    (h : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result)
    (hs : SignedSearch data B σ k μ H)
    (hA : T.Represents (supportRegion data σ.factor k H))
    (hW : W < D) (hδ : 0 ≤ δ)
    (hh : closedStrip T.chart R ⊆ H) :
    let E := T.extendRegion (supportRegion data σ.factor k H) (2*d)
    IsCompact E ∧ E ⊆ H ∧ ExpansionBound data σ.factor (k+δ) E ∧
      E ⊆ supportRegion data σ.factor (k+δ) H := by
  have h₀ := h.narrow.1
  have h₁ := h.narrow.2
  have h₂ := h.size
  have hR' : 2*d < R := by linarith [h₂.1,h₂.2]
  have hw := hR'.trans hR
  have hc := FaceTube.extend_compact hw hs.compact_region
  have hi : T.extendRegion (supportRegion data σ.factor k H) (2*d) ⊆ H := by
    apply FaceTube.extend_subset hw (hs.free.trans interior_subset)
    intro p hp ht
    apply hh
    exact ⟨T.chart.symm p,⟨⟨by linarith [ht.1],ht.2.trans hR'.le⟩,mem_univ _⟩,T.chart.right_inv hp⟩
  have he := hA.extend_expansion (by positivity : 0 < 2*d) hw
    ((supportRegion_bound data σ.factor k H).mono_level (le_add_of_nonneg_right hδ))
    (fun p hp ht => ⟨(h.rim p hp ht).1.le,(h.rim p hp ht).2⟩)
  exact ⟨hc,hi,he,he.subset_region hc.isClosed hi⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
