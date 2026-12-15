import JSPPenrose.SignedLevelPullback
import JSPPenrose.FaceAmbientControl
import JSPPenrose.SearchTubeExpansion

/-! In the retained part of the ambient tube the inserted fields have the same signed expansions as the compact strip. -/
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

set_option maxHeartbeats 360000

omit [CompactSpace S] in
theorem FaceTube.inverse_mem (T : FaceTube X)
    (h : p ∈ inverseStrip (left:=a) (right:=b) T.chart) :
    p ∈ (T.stripMap (a:=a) (b:=b)).target := by
  refine ⟨h.1,?_⟩
  change T.chart.symm p ∈ (ProductCollar.compactTimeChart (nativeLeft:=a) (nativeRight:=b)).target
  rw [ProductCollar.compactTimeChart_target]
  exact ⟨h.2,mem_univ _⟩

theorem FaceInsertion.level (h : FaceInsertion T P ha hb r d l u scale m result)
    (ha' : a < -r) (hb' : r < b)
    (hp : p ∈ openStrip T.chart r)
    (hret : -P.depth (T.chart.symm p).2 ≤ (T.chart.symm p).1)
    (s : ℝ) (g : S × Icc a b → ℝ)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g) :
    signedLevel (T.blend P ha hb d l u scale) s g (compactInverse T.chart p) =
      signedLevel result s (g ∘ compactInverse T.chart) p ∧
    (mvfderiv (I:=𝓡∂ 3) g (compactInverse T.chart p) ≠ 0 ↔
      mvfderiv (I:=𝓡∂ 3) (g ∘ compactInverse T.chart) p ≠ 0) := by
  have ht := (T.point_inverse ha' hb' (hb'.trans hb) hp).1
  have hc := mem_interiorSmoothCoordinateChart_source (T.interior ht.1)
  refine signedLevel_pullback (T.blend P ha hb d l u scale) result
    (T.stripMap (a:=a) (b:=b)).symm (T.stripMap_inverse_smooth (a:=a) (b:=b))
    (T.stripMap_smooth (a:=a) (b:=b)) s (T.inverse_mem ht) hc (f:=g)
    ((hg.of_le (by simp)).contMDiffAt) ?_
  filter_upwards [h.inside p hp hret] with z hz v w
  rw [hz.1,hz.2]
  exact ⟨rfl,rfl⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
