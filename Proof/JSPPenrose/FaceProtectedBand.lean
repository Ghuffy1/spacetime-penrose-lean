import JSPPenrose.FaceInsertionLevel
import JSPPenrose.SearchSignedInterval

/-! A compact portion of the tube includes the entire attached side and a fixed strip of positive width. -/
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

def FaceTube.band (T : FaceTube X) (P : FaceProfile X σ D η) (W : ℝ) : Set M :=
  {p | p ∈ T.chart.target ∧ -P.depth (T.chart.symm p).2 ≤ (T.chart.symm p).1 ∧
    (T.chart.symm p).1 ≤ W}

omit [CompactSpace S] in
theorem FaceTube.band_open (hw : r < T.width) (hD : D < r) (hW : W < r)
    (hp : p ∈ T.band P W) : p ∈ openStrip T.chart r := by
  rw [mem_openStrip_iff T.chart T.width r T.source hw.le]
  have hz : P.depth (T.chart.symm p).2 < D := P.fits _
  exact ⟨hp.1,(neg_lt_neg (hz.trans hD)).trans_le hp.2.1,hp.2.2.trans_lt hW⟩

theorem FaceTube.band_compact (hw : r < T.width) (hD : D < r) (hW : W < r) :
    IsCompact (T.band P W) := by
  let E : Set (ℝ × S) := (Icc (-r) r ×ˢ univ) ∩ {z | -P.depth z.2 ≤ z.1 ∧ z.1 ≤ W}
  have he : IsCompact E :=
    (isCompact_Icc.prod isCompact_univ).inter_right
      ((isClosed_le (P.depth_smooth.continuous.comp continuous_snd).neg continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  have hs : E ⊆ T.chart.source := by
    intro z hz
    rw [T.source]
    exact ⟨⟨(neg_lt_neg hw).trans_le hz.1.1.1,hz.1.1.2.trans_lt hw⟩,mem_univ _⟩
  have heq : T.band P W = T.chart '' E := by
    ext p
    constructor
    · intro hp
      have hz := (mem_openStrip_iff T.chart T.width r T.source hw.le p).mp
        (FaceTube.band_open hw hD hW hp)
      exact ⟨T.chart.symm p,⟨⟨⟨hz.2.1.le,hz.2.2.le⟩,mem_univ _⟩,hp.2⟩,T.chart.right_inv hp.1⟩
    rintro ⟨z,hz,rfl⟩
    refine ⟨T.chart.map_source (hs hz),?_⟩
    rw [T.chart.left_inv (hs hz)]
    exact hz.2
  rw [heq]
  exact he.image_of_continuousOn (T.chart.continuousOn.mono hs)

omit [CompactSpace S] in
theorem FaceTube.band_strip (ha' : a < -r) (hb' : r < b) (hw : r < T.width)
    (hD : D < r) (hW : W < r) (hp : p ∈ T.band P W) :
    p ∈ inverseStrip (left:=a) (right:=b) T.chart ∧
    compactTime (compactInverse (left:=a) (right:=b) T.chart p) = (T.chart.symm p).1 :=
  T.point_inverse ha' hb' hw (FaceTube.band_open hw hD hW hp)

end JSPPenrose.FixedProfileJet.ExhaustionData
