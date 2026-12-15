import JSPPenrose.TubeExitCoordinates

/-! Location and differential of the terminal portion of an inserted collar in ambient coordinates. -/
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

namespace FaceTube
variable (T : FaceTube X) (P : FaceProfile X σ D η)

theorem exit_strip (hr : r < T.width) (hD : 2*D < r)
    (hp : p ∈ T.chart.target) (ht : (T.exit P p).2 ∈ Icc (7/8 : ℝ) (5/4)) :
    p ∈ openStrip T.chart r ∧ (T.chart.symm p).1 < 0 := by
  have hd := P.depth_pos (T.chart.symm p).2
  have hl : P.depth (T.chart.symm p).2 < D := P.fits (T.chart.symm p).2
  have hn : (T.chart.symm p).1 < 0 := by
    rw [T.exit_location P]
    exact mul_neg_of_neg_of_pos (by linarith only [ht.1]) hd
  refine ⟨(mem_openStrip_iff T.chart T.width r T.source hr.le p).mpr ⟨hp,?_,?_⟩,hn⟩
  · rw [T.exit_location P]
    nlinarith only [hl,hD,hd,mul_le_mul_of_nonneg_right ht.2 hd.le]
  · linarith

theorem exit_retained (ht : (T.exit P p).2 ≤ 1) :
    -P.depth (T.chart.symm p).2 ≤ (T.chart.symm p).1 := by
  rw [T.exit_location P]
  linarith only [mul_le_mul_of_nonneg_right ht (P.depth_pos (T.chart.symm p).2).le]

theorem exit_below (h : -P.depth (T.chart.symm p).2 < (T.chart.symm p).1) :
    (T.exit P p).2 < 1 := by
  rw [T.exit_time,div_lt_iff₀ (P.depth_pos _)]
  linarith

theorem exit_direct (hp : p ∈ inverseStrip (left:=a) (right:=b) T.chart) :
    T.exit P p = P.direct (compactInverse (left:=a) (right:=b) T.chart p) := by
  have he : NormalCollarData.compactTime (compactInverse (left:=a) (right:=b) T.chart p) =
      (T.chart.symm p).1 := by
    change (projIcc a b (Fact.out : a < b).le (T.chart.symm p).1).val = _
    rw [projIcc_of_mem (Fact.out : a < b).le ⟨hp.2.1.le,hp.2.2.le⟩]
  refine Prod.ext rfl ?_
  change (T.chart.symm p).1 * P.weight (T.chart.symm p).2 =
    NormalCollarData.compactTime (compactInverse (left:=a) (right:=b) T.chart p) * P.weight (T.chart.symm p).2
  rw [he]

theorem exit_vector (hp : p ∈ inverseStrip (left:=a) (right:=b) T.chart)
    (v : SpatialTangent p) :
    (mfderiv (𝓡∂ 3) model (T.exit P) p v : SurfacePoint × ℝ) =
      mfderiv (𝓡∂ 3) model P.direct (compactInverse (left:=a) (right:=b) T.chart p)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactInverse (left:=a) (right:=b) T.chart) p v) := by
  let A := compactInverse (left:=a) (right:=b) T.chart
  have he : (T.exit P : M → S × ℝ) =ᶠ[𝓝 p] P.direct ∘ A :=
    ((inverseStrip_isOpen T.chart).eventually_mem hp).mono (fun _ hz => T.exit_direct P hz)
  have hd := he.mfderiv_eq (I:=𝓡∂ 3) (I':=model)
  have hc : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ A p :=
    (compactInverse_smoothOn (left:=a) (right:=b) T.chart T.backward).contMDiffAt
      ((inverseStrip_isOpen T.chart).mem_nhds hp)
  rw [mfderiv_comp p (P.direct_smooth.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))] at hd
  exact congrArg (fun d => d v) hd

end FaceTube

end JSPPenrose.FixedProfileJet.ExhaustionData
