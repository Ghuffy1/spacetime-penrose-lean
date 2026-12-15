import JSPPenrose.TaperedTerminalGerm

/-! The intrinsic horizontal estimate controls arbitrary tangent vectors all the way from the original seam to the terminal slice. -/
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


theorem FaceProfile.direct_lower (q : S × Icc a b) (ht : (P.direct q).2 ∈ Icc (0:ℝ) 1)
    (v : SpatialTangent q) :
    (1+η)⁻¹^2 * Y.inducedMetric data (P.direct q).1
      (mfderiv (𝓡∂ 3) model P.direct q v).1 (mfderiv (𝓡∂ 3) model P.direct q v).1 ≤
      (P.outward (a:=a) (b:=b)).metric.inner q v v := by
  let x := P.direct q
  let w := mfderiv (𝓡∂ 3) model P.direct q v
  have h : 0 ≤ Y.inducedMetric data x.1 w.1 w.1 := by
    by_cases hv : w.1 = 0
    · simp [hv]
    exact (Y.inducedMetric_pos data _ _ hv).le
  have hl := mul_le_mul_of_nonneg_right (P.uniform x.2 ht x.1).1 h
  change _ ≤ metricForm Y data (collarLapse P.first P.second P.scale)
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale)
    x w w
  rw [metricForm_apply]
  exact hl.trans (le_add_of_nonneg_left (by rw [mul_assoc]; exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)))

include I in
theorem SignedInsertion.horizontal (hp : p ∈ T.chart.target)
    (ht : (T.exit P p).2 ∈ Icc (0:ℝ) 1) (v : SpatialTangent p) :
    (1+η)⁻¹^2 * Y.inducedMetric data (T.exit P p).1
      (mfderiv (𝓡∂ 3) model (T.exit P) p v).1 (mfderiv (𝓡∂ 3) model (T.exit P) p v).1 ≤
      result.metric.inner p v v := by
  have hw := I.size.2.trans hR
  have hret := T.exit_retained P ht.2
  have hd : P.depth (T.chart.symm p).2 < D := P.fits _
  have hn : (T.chart.symm p).1 ≤ 0 := by
    rw [T.exit_location P]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) (P.depth_pos _).le
  have h₀ := P.scale_pos.trans P.scale_lt
  have hs : p ∈ openStrip T.chart r := by
    rw [mem_openStrip_iff T.chart T.width r T.source hw.le]
    exact ⟨hp,by linarith [I.size.1],by linarith [I.size.1]⟩
  have he := (I.insertion.inside p hs hret).self_of_nhds
  let A := compactInverse (left := -R) (right := R) T.chart
  obtain ⟨hi,ha⟩ := T.point_inverse (neg_lt_neg I.size.2) I.size.2 hw hs
  have hh := T.inner_germ P (neg_lt_neg hR) hR I.narrow.1 I.interpolation.1
    I.interpolation.2.1 I.scale_positive (A p) (ha.trans_le hn)
  have hg := hh.metric.self_of_nhds
  rw [he.1,T.exit_vector P hi v,T.exit_direct P hi]
  change _ ≤ (T.blend P (neg_lt_neg hR) hR d l u scale).metric.inner (A p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) A p v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) A p v)
  rw [hg]
  rw [T.exit_direct P hi] at ht
  exact P.direct_lower (A p) ht _

end JSPPenrose.FixedProfileJet.ExhaustionData
