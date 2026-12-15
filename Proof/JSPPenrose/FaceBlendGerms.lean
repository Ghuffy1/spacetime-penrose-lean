import JSPPenrose.FaceProfileSmoothing
import JSPPenrose.FaceRetention
import JSPPenrose.LocalConstraintIdentity
import JSPPenrose.FullMetricIntrinsicRecovery
import JSPPenrose.NormalCollarPullbackCancellation

/-! The two unaltered regions and the constraint transfer for one smoothing of the search face. -/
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

variable (T : FaceTube X) (P : FaceProfile X σ D η)
    {d l u scale m : ℝ} (ha : -T.width < a) (hb : b < T.width)

omit [CompactSpace S] in
theorem margin_congr {D₁ D₂ : SmoothInitialData M} (h : SameNear D₁ D₂ p) :
    constraintMargin D₁ p = constraintMargin D₂ p := by
  unfold constraintMargin
  rw [h.constraints.1,h.constraints.2]

theorem FaceTube.inner_germ (hd : 0 < d) (hl : 1/2 < l) (ho : l < u)
    (hs : 0 < scale) (p : S × Icc a b) (h : compactTime p ≤ 0) :
    SameNear (T.blend P ha hb d l u scale) P.outward p := by
  have hg := SmoothInitialData.fullExactSmoothedData_joined_germs
    (T.original ha hb) P.outward compactTime compactTime_smooth (d/3) (2*d/3) l u scale p
    (by linarith) ho (by positivity) (by linarith) hs h
  exact ⟨hg.mono fun _ hp => hp.1, hg.mono fun _ hp => hp.2⟩

theorem FaceTube.outer_germ (hd : 0 < d) (ho : l < u) (hu : u < 1)
    (hs : 2/d ≤ scale) (p : S × Icc a b) (h : 2*d/3 < compactTime p) :
    SameNear (T.blend P ha hb d l u scale) (T.original ha hb) p := by
  have hs₀ := (div_pos (by norm_num : (0:ℝ) < 2) hd).trans_le hs
  have hprod := (div_le_iff₀ hd).mp hs
  have ht : u < scale * compactTime p := by
    linarith only [hu,hprod,mul_lt_mul_of_pos_left h hs₀]
  have hg := SmoothInitialData.fullExactSmoothedData_original_germs
    (T.original ha hb) P.outward compactTime compactTime_smooth (d/3) (2*d/3) l u scale p
    (by linarith) ho h ht
  exact ⟨hg.mono fun _ hp => hp.1, hg.mono fun _ hp => hp.2⟩

theorem FaceTube.original_margin (p : S × Icc a b)
    (ha' : a < compactTime p) (hb' : compactTime p < b) :
    constraintMargin (T.original ha hb) p =
      constraintMargin data (compactMap T.chart p) := by
  have h := compact_original_constraint_densities data T.chart T.forward T.backward
    (T.contains ha hb) p ha' hb'
  unfold constraintMargin original
  rw [h.1,h.2]

end JSPPenrose.FixedProfileJet.ExhaustionData
