import JSPPenrose.TaperedLengthBounds

/-! A single strip with bounded support and fixed coordinate levels on both faces of the attachment. -/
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



open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

variable {R α cap : ℝ} {V : Set M}

open EmbeddedSurface



variable {β L a₀ : ℝ} [Fact (-R < R)] {hw : R < T.width}
attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable [T2Space M]
variable (J : TaperedInsertion T σ D η hw k Δ a₀ m ε cap H)

open ProductCollar

local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable (A : DepthClock J.profile.depth)

namespace TaperedInsertion
omit [T2Space M]

def shortStrip : OpenPartialHomeomorph M (ℝ × S) :=
  ((J.strip A).symm.restrOpen (Ioo (-1-D) R ×ˢ (univ : Set S))
    (isOpen_Ioo.prod isOpen_univ)).symm

include J in
theorem strip_size : 0 < D ∧ 2*D < R := by
  have h := J.shift.localData.signed.size
  exact ⟨J.profile.scale_pos.trans J.profile.scale_lt,h.1.trans h.2⟩

theorem short_source : (J.shortStrip A).source =
    {q | q ∈ T.chart.target ∧ (J.strip A q).1 ∈ Ioo (-1-D) R} := by
  have hs : (J.strip A).source = T.chart.target := J.tube.normalized_source J.profile A
  ext p
  change (p ∈ (J.strip A).source ∧ J.strip A p ∈ Ioo (-1-D) R ×ˢ (univ : Set S)) ↔ _
  rw [hs]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,mem_univ _⟩⟩

theorem short_box {x : ℝ × S} (hx : x.1 ∈ Ioo (-1-D) R) :
    x ∈ (J.shortStrip A).target :=
  ⟨J.tube.normalized_target J.profile A J.strip_size.2 hw ⟨hx.1.le,hx.2.le⟩,hx,mem_univ _⟩

theorem short_location (hp : p ∈ (J.shortStrip A).source) :
    p ∈ closedStrip T.chart R := by
  rw [J.short_source A] at hp
  obtain ⟨hD,hR⟩ := J.strip_size
  have hr : 0 ≤ R := by linarith
  apply (mem_closedStrip_iff T.chart T.width R T.source hw p).mpr
  refine ⟨hp.1,?_,(J.tube.normalized_upper J.profile A p hr).mp hp.2.2.le⟩
  let z := (T.chart.symm p).2
  let s := (T.chart.symm p).1
  have hd : J.profile.depth z < D := J.profile.fits z
  change -R ≤ s
  by_cases hs : s ≤ -J.profile.depth z
  · have hi : -1-D < (A.chart (s,z)).1 := hp.2.1
    rw [A.inner hs] at hi
    simp only at hi
    linarith
  linarith

theorem short_region (hp : p ∈ (J.shortStrip A).source) :
    p ∈ J.shift.region ↔ -1 < (J.shortStrip A p).1 := by
  rw [J.short_source A] at hp
  exact (J.represents.sheet_iff hp.1).trans (J.tube.normalized_depth J.profile A p).2.1.symm

theorem short_trapped (hp : p ∈ (J.shortStrip A).source) :
    p ∈ supportRegion data σ.factor k H ↔ (J.shortStrip A p).1 ≤ 0 := by
  rw [J.short_source A] at hp
  exact (J.represents.side p hp.1).trans (J.tube.normalized_upper J.profile A p le_rfl).symm

theorem short_cover (hp : p ∈ J.shift.region) (hf : p ∈ supportRegion data σ.factor k H) :
    p ∈ (J.shortStrip A).source := by
  rw [J.short_source A]
  have hx := (hp.resolve_left (fun hn => hn hf)).1
  have ht : -1 < (J.strip A p).1 := (J.tube.normalized_depth J.profile A p).2.1.mpr
    ((J.represents.sheet_iff hx).mp hp)
  have he : (J.strip A p).1 ≤ 0 :=
    (J.tube.normalized_upper J.profile A p le_rfl).mpr ((J.represents.side p hx).mp hf)
  obtain ⟨hD,hR⟩ := J.strip_size
  exact ⟨hx,by linarith,by linarith⟩

end TaperedInsertion

end JSPPenrose.FixedProfileJet.ExhaustionData
