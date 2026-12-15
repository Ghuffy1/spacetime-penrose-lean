import JSPPenrose.SearchPairDomains

/-! The part of the original ambient manifold used as an open sheet after adding one collar. Its far side stops at the variable terminal height. -/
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

def FaceTube.sheet (T : FaceTube X) (A : Set M) (P : FaceProfile X σ D η) : Set M :=
  Aᶜ ∪ {p | p ∈ T.chart.target ∧ -P.depth (T.chart.symm p).2 < (T.chart.symm p).1}

def FaceTube.retained (T : FaceTube X) (A : Set M) (d : ℝ) : Set M :=
  (_root_.interior (T.extendRegion A d))ᶜ

omit [CompactSpace S] in
theorem FaceTube.sheet_open (hA : IsClosed A) : IsOpen (T.sheet A P) := by
  refine hA.isOpen_compl.union ?_
  have ho : IsOpen {z : ℝ × S | -P.depth z.2 < z.1} :=
    isOpen_lt (P.depth_smooth.continuous.comp continuous_snd).neg continuous_fst
  exact T.chart.continuousOn_symm.isOpen_inter_preimage T.chart.open_target ho

omit [CompactSpace S] in
theorem FaceTube.Represents.sheet_iff (h : T.Represents A) (hp : p ∈ T.chart.target) :
    p ∈ T.sheet A P ↔ -P.depth (T.chart.symm p).2 < (T.chart.symm p).1 := by
  constructor
  · rintro (hh|hh)
    · exact (neg_lt_zero.mpr (P.depth_pos _)).trans (lt_of_not_ge fun hz => hh ((h.side p hp).mpr hz))
    exact hh.2
  exact fun ht => Or.inr ⟨hp,ht⟩

omit [CompactSpace S] in
theorem FaceTube.Represents.retained_outside (h : T.Represents A) (hd : 0 < d)
    (hp : p ∈ T.retained A d) : p ∉ A := fun ha => hp (h.cover hd ha)

omit [CompactSpace S] in
theorem FaceTube.Represents.retained_iff (h : T.Represents A) (hd : 0 < d)
    (hp : p ∈ T.chart.target) :
    p ∈ T.retained A d ↔ d ≤ (T.chart.symm p).1 := by
  constructor
  · exact fun hv => le_of_not_gt fun ht => hv (mem_interior_iff_mem_nhds.mpr (h.extend_near hd hp ht))
  intro hle hmem
  let z := (T.chart.symm p).2
  let γ : ℝ → M := fun t => T.chart (t,z)
  have hv : ContinuousAt (fun t : ℝ => (t,z)) (T.chart.symm p).1 :=
    continuousAt_id.prodMk continuousAt_const
  have hm : ((T.chart.symm p).1,z) ∈ T.chart.source := T.chart.map_target hp
  have hγ : ContinuousAt γ (T.chart.symm p).1 := (T.chart.continuousAt hm).comp (f := fun t : ℝ => (t,z)) hv
  have h₀ : γ (T.chart.symm p).1 = p := T.chart.right_inv hp
  have hc : Tendsto γ (𝓝[>] (T.chart.symm p).1) (𝓝 p) := by
    rw [ContinuousAt,h₀] at hγ
    exact hγ.mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠ t in 𝓝[>] (T.chart.symm p).1, (t,z) ∈ T.chart.source :=
    (hv.eventually (T.chart.open_source.eventually_mem hm)).filter_mono nhdsWithin_le_nhds
  have hx := hc.eventually (mem_interior_iff_mem_nhds.mp hmem)
  obtain ⟨t,ht,hs,hu⟩ := (show ∀ᶠ t in 𝓝[>] (T.chart.symm p).1, (T.chart.symm p).1 < t
    from self_mem_nhdsWithin).and (ha.and hx) |>.exists
  have hle' := (h.extend_iff hd.le (T.chart.map_source hs)).mp hu
  rw [T.chart.left_inv hs] at hle'
  exact (hle.trans_lt ht).not_ge hle'

end JSPPenrose.FixedProfileJet.ExhaustionData
