import JSPPenrose.TubeExitRegion

/-! The original fields of the insertion are already a time-symmetric product through the terminal slice. -/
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

open ProductCollar
variable {R β α : ℝ} {V : Set M}
set_option maxHeartbeats 540000

variable [Fact (-R < R)] {hR : R < T.width} {δ : ℝ}

variable (I : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result)


theorem SignedInsertion.scale_positive
    (I : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result) :
    0 < scale :=
  (div_pos (by norm_num : (0:ℝ) < 2) I.narrow.1).trans_le I.interpolation.2.2.2

include I in
theorem SignedInsertion.exit_germ {x : M} (hp : x ∈ T.chart.target)
    (ht : (T.exit P x).2 ∈ Ioc (7/8 : ℝ) 1) :
    ∀ᶠ p in 𝓝 x, result.secondFundamentalForm p = 0 ∧
    ∀ v w : SpatialTangent p, result.metric.inner p v w =
      P.exitLapse (T.exit P p).1 ^ 2 * (mfderiv (𝓡∂ 3) model (T.exit P) p v).2 *
          (mfderiv (𝓡∂ 3) model (T.exit P) p w).2 +
        P.exitMetric (T.exit P p).1 (mfderiv (𝓡∂ 3) model (T.exit P) p v).1
          (mfderiv (𝓡∂ 3) model (T.exit P) p w).1 := by
  have hw := I.size.2.trans hR
  have hu := (T.exit_strip P hw I.size.1 hp ⟨ht.1.le,ht.2.trans (by norm_num)⟩).1
  have he' := I.insertion.inside x hu (T.exit_retained P ht.2)
  have hv : x ∈ (T.exit P).source := by rw [T.exit_source]; exact hp
  have hn' := ((T.exit P).continuousAt hv).snd.eventually
    (Ioo_mem_nhds ht.1 (ht.2.trans_lt (by norm_num : (1:ℝ)<5/4)))
  filter_upwards [T.chart.open_target.eventually_mem hp,hn',he'] with p hp' ht' he
  obtain ⟨hs,hn⟩ := T.exit_strip P hw I.size.1 hp' (Ioo_subset_Icc_self ht')
  let A := compactInverse (left := -R) (right := R) T.chart
  obtain ⟨hi,ha⟩ := T.point_inverse (neg_lt_neg I.size.2) I.size.2 hw hs
  have hh := T.inner_germ P (neg_lt_neg hR) hR I.narrow.1 I.interpolation.1
    I.interpolation.2.1 I.scale_positive (A p) (ha.trans_le hn.le)
  have hg := hh.metric.self_of_nhds
  have hk := hh.tensor.self_of_nhds
  have hx : 7/8 < (P.direct (A p)).2 := by
    rw [← T.exit_direct P hi]
    exact ht'.1
  constructor
  · ext v w
    rw [he.2]
    change (T.blend P (neg_lt_neg hR) hR d l u scale).secondFundamentalForm (A p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) A p v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) A p w) = _
    rw [hk,P.direct_zero _ hx]
    rfl
  intro v w
  rw [he.1,T.exit_vector P hi v,T.exit_vector P hi w,T.exit_direct P hi]
  change (T.blend P (neg_lt_neg hR) hR d l u scale).metric.inner (A p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) A p v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) A p w) = _
  rw [hg]
  exact P.direct_metric _ hx _ _

include I in
theorem SignedInsertion.exit_fields (hp : p ∈ T.chart.target)
    (ht : (T.exit P p).2 ∈ Ioc (7/8 : ℝ) 1) :
    result.secondFundamentalForm p = 0 ∧
    ∀ v w : SpatialTangent p, result.metric.inner p v w =
      P.exitLapse (T.exit P p).1 ^ 2 * (mfderiv (𝓡∂ 3) model (T.exit P) p v).2 *
          (mfderiv (𝓡∂ 3) model (T.exit P) p w).2 +
        P.exitMetric (T.exit P p).1 (mfderiv (𝓡∂ 3) model (T.exit P) p v).1
          (mfderiv (𝓡∂ 3) model (T.exit P) p w).1 :=
  (I.exit_germ hp ht).self_of_nhds

end JSPPenrose.FixedProfileJet.ExhaustionData
