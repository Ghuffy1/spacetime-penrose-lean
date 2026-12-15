import JSPPenrose.SearchSignedInterval

/-! A continuous ordering of leaves through the seam with smooth individual defining functions. -/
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

variable (P : FaceProfile X σ D η)

def FaceProfile.leafOrder (p : S × Icc a b) : ℝ :=
  min (P.relativeTime p) 0 + max (compactTime p) 0

def FaceProfile.leafTest (p : S × Icc a b) : S × Icc a b → ℝ :=
  if compactTime p < 0 then P.relativeTime else compactTime

omit [CompactSpace S] in
theorem FaceProfile.leafOrder_continuous : Continuous (P.leafOrder (a:=a) (b:=b)) :=
  (P.relative_smooth.continuous.min continuous_const).add (compactTime_smooth.continuous.max continuous_const)

omit [CompactSpace S] in
theorem FaceProfile.leafTest_smooth (p : S × Icc a b) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (P.leafTest p) := by
  unfold FaceProfile.leafTest
  split
  · exact P.relative_smooth
  · exact compactTime_smooth

omit [CompactSpace S] [Fact (a < b)] in
theorem FaceProfile.leafOrder_nonpos {p : S × Icc a b} (hp : compactTime p ≤ 0) :
    P.leafOrder p = P.relativeTime p := by
  have hh : P.relativeTime p ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp (P.depth_pos p.1).le
  rw [leafOrder,min_eq_left hh,max_eq_right hp,add_zero]

omit [CompactSpace S] [Fact (a < b)] in
theorem FaceProfile.leafOrder_nonneg {p : S × Icc a b} (hp : 0 ≤ compactTime p) :
    P.leafOrder p = compactTime p := by
  have hh : 0 ≤ P.relativeTime p := div_nonneg hp (P.depth_pos p.1).le
  rw [leafOrder,min_eq_right hh,max_eq_left hp,zero_add]

omit [CompactSpace S] in
theorem FaceProfile.leafTest_order (p : S × Icc a b) :
    ∀ᶠ q in 𝓝 p, (P.leafOrder q ≤ P.leafOrder p ↔ P.leafTest p q ≤ P.leafTest p p) ∧
      (P.leafOrder p ≤ P.leafOrder q ↔ P.leafTest p p ≤ P.leafTest p q) := by
  have hc : ContinuousAt compactTime p := compactTime_smooth.continuous.continuousAt
  rcases lt_trichotomy (compactTime p) 0 with hp|hp|hp
  · filter_upwards [hc.eventually (eventually_lt_nhds hp)] with q (hq : compactTime q < 0)
    rw [P.leafOrder_nonpos hp.le,P.leafOrder_nonpos hq.le,leafTest,ite_eq_left hp]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · apply Eventually.of_forall
    intro q
    rw [P.leafOrder_nonneg hp.ge,leafTest,ite_eq_right hp.ge.not_gt,hp]
    by_cases hq : compactTime q < 0
    · have hr : P.relativeTime q < 0 := div_neg_of_neg_of_pos hq (P.depth_pos q.1)
      rw [P.leafOrder_nonpos hq.le]
      exact ⟨iff_of_true hr.le hq.le,iff_of_false hr.not_ge hq.not_ge⟩
    rw [P.leafOrder_nonneg (le_of_not_gt hq)]
    exact ⟨Iff.rfl,Iff.rfl⟩
  filter_upwards [hc.eventually (eventually_gt_nhds hp)] with q (hq : 0 < compactTime q)
  rw [P.leafOrder_nonneg hp.le,P.leafOrder_nonneg hq.le,leafTest,ite_eq_right hp.le.not_gt]
  exact ⟨Iff.rfl,Iff.rfl⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
