import JSPPenrose.SearchBoundaryTube

/-! Adjoining a thin original strip keeps the search region compact and gives the required sublevel description near the outer rim. -/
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

def FaceTube.extendRegion (T : FaceTube X) (A : Set M) (d : ℝ) : Set M :=
  A ∪ T.chart '' (Icc (0:ℝ) d ×ˢ univ)

omit [CompactSpace S] in
theorem FaceTube.rim_source (hd : d < T.width) :
    (Icc (0:ℝ) d ×ˢ univ) ⊆ T.chart.source := by
  rw [T.source]
  exact fun _ hz => ⟨⟨(neg_lt_zero.mpr T.positive).trans_le hz.1.1,hz.1.2.trans_lt hd⟩,hz.2⟩

theorem FaceTube.extend_compact (hd : d < T.width) (hA : IsCompact A) :
    IsCompact (T.extendRegion A d) :=
  hA.union ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (T.chart.continuousOn.mono (FaceTube.rim_source hd)))

omit [CompactSpace S] in
theorem FaceTube.extend_subset (hd : d < T.width) (hA : A ⊆ H)
    (ht : ∀ p ∈ T.chart.target, (T.chart.symm p).1 ∈ Icc (0:ℝ) d → p ∈ H) :
    T.extendRegion A d ⊆ H := by
  rintro p (hp|⟨z,hz,rfl⟩)
  · exact hA hp
  have h := FaceTube.rim_source hd hz
  exact ht _ (T.chart.map_source h) (by rw [T.chart.left_inv h]; exact hz.1)

omit [CompactSpace S] in
theorem FaceTube.Represents.extend_iff (h : T.Represents A) (hd : 0 ≤ d)
    (hp : p ∈ T.chart.target) :
    p ∈ T.extendRegion A d ↔ (T.chart.symm p).1 ≤ d := by
  have hmem := T.chart.map_target hp
  constructor
  · rintro (ha|⟨z,hz,hzp⟩)
    · exact ((h.side _ hp).mp ha).trans hd
    by_cases hw : d < T.width
    · rw [← hzp,T.chart.left_inv (FaceTube.rim_source hw hz)]
      exact hz.1.2
    rw [T.source] at hmem
    exact hmem.1.2.le.trans (le_of_not_gt hw)
  intro he
  rcases le_total (T.chart.symm p).1 0 with hp₀|hp₀
  · exact Or.inl ((h.side _ hp).mpr hp₀)
  exact Or.inr ⟨T.chart.symm p,⟨⟨hp₀,he⟩,mem_univ _⟩,T.chart.right_inv hp⟩

omit [CompactSpace S] in
theorem FaceTube.Represents.extend_near (h : T.Represents A) (hd : 0 < d)
    (hp : p ∈ T.chart.target) (ht : (T.chart.symm p).1 < d) :
    T.extendRegion A d ∈ 𝓝 p := by
  have hc := continuous_fst.continuousAt.comp (T.chart.continuousAt_symm hp)
  filter_upwards [T.chart.open_target.eventually_mem hp,hc.eventually (eventually_lt_nhds ht)]
    with q hq hl
  exact (h.extend_iff hd.le hq).mpr hl.le

end JSPPenrose.FixedProfileJet.ExhaustionData
