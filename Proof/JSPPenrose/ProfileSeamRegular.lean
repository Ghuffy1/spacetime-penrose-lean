import JSPPenrose.SignedLevelOrder
import JSPPenrose.ProfileRelativeTime
import JSPPenrose.TimeExpansionStrip

/-! The two defining functions at the seam are regular and induce the same oriented leaf. -/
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

attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable (P : FaceProfile X σ D η)
open Matrix EllipticPdes.Sobolev CompactFlatHessian CollarCoordinates CollarConstraint
set_option maxHeartbeats 380000

omit [CompactSpace S] in
theorem strip_regular (p : S × Icc a b)
    (h₁ : a < compactTime p) (h₂ : compactTime p < b) :
    mvfderiv (I:=𝓡∂ 3) compactTime p ≠ 0 := by
  let c := ProductCollar.interiorChart (left:=a) (right:=b) p.1
  have hp : p ∈ c.chart.source := interiorChart_at p h₁ h₂
  have hy := c.chart.map_source hp
  have he : compactTime ∘ c.chart.symm =ᶠ[𝓝 (c.chart p)] (fun z => z 0) := by
    filter_upwards [c.chart.open_target.eventually_mem hy] with y hl
    rw [ProductCollar.interiorChart_target] at hl
    exact compact_coordinate_time p.1 y hl.2.1 hl.2.2
  have h : grad (compactTime ∘ c.chart.symm) (c.chart p) = grad (fun z => z 0) (c.chart p) :=
    funext fun i => partialDerivative_congr he i
  have hh := regular_of_time_covector (f:=compactTime) hy
    (compactTime_smooth.contMDiffAt.mdifferentiableAt (by simp))
    (by rw [h,time_grad]; exact timeAxis_ne_zero)
  rwa [c.chart.left_inv hp] at hh

omit [CompactSpace S] in
theorem FaceProfile.relative_regular_zero (p : S × Icc a b) (h₁ : a < 0) (h₂ : 0 < b)
    (hp : compactTime p = 0) :
    mvfderiv (I:=𝓡∂ 3) P.relativeTime p ≠ 0 := by
  have hproj := contMDiff_fst.comp (ProductCollar.rechartedInclusion_smooth (S:=S) (left:=a) (right:=b))
  let D := fun q : S × Icc a b => P.depth q.1
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ D := P.depth_smooth.comp hproj
  have he : (compactTime (left:=a) (right:=b) (S:=S)) = P.relativeTime * D := by
    funext q
    exact (div_mul_cancel₀ (compactTime q) (P.depth_pos q.1).ne').symm
  intro hd
  apply strip_regular p (h₁.trans_eq hp.symm) (hp.trans_lt h₂)
  have hz : P.relativeTime p = 0 := by
    change compactTime p / P.depth p.1 = 0
    rw [hp,zero_div]
  rw [he,mvfderiv_mul (P.relative_smooth.contMDiffAt.mdifferentiableAt (by simp))
    (hf.contMDiffAt.mdifferentiableAt (by simp)),hd,hz]
  simp

omit [CompactSpace S] in
theorem FaceProfile.same_zero (F : SmoothInitialData (S × Icc a b)) (s : ℝ)
    (p : S × Icc a b) (h₁ : a < 0) (h₂ : 0 < b) (hp : compactTime p = 0) :
    signedLevel F s compactTime p = signedLevel F s P.relativeTime p := by
  have hl := h₁.trans_eq hp.symm
  have hu := hp.trans_lt h₂
  refine signedLevel_same_leaf F s (interiorChart_at p hl hu)
    ((compactTime_smooth.of_le (by simp)).contMDiffAt) ((P.relative_smooth.of_le (by simp)).contMDiffAt)
    (strip_regular p hl hu) (P.relative_regular_zero p h₁ h₂ hp) ?_
  apply Eventually.of_forall
  intro q
  change compactTime q ≤ compactTime p ↔ compactTime q / P.depth q.1 ≤ compactTime p / P.depth p.1
  rw [hp,zero_div,div_le_iff₀ (P.depth_pos _),zero_mul]

end JSPPenrose.FixedProfileJet.ExhaustionData
