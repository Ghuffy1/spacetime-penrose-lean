import JSPPenrose.TerminalLeafTest
import JSPPenrose.SearchShiftRange

/-! The outgoing model is exactly time symmetric and has a fixed horizontal metric and lapse on the entire terminal product. -/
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

namespace FaceProfile
variable (P : FaceProfile X σ D η)

def exitLapse (z : S) := P.scale * P.second z

def exitMetric (z : S) (v w : SurfacePoint) :=
  Real.exp (2*collarFactor P.first P.second (X.seamInitialCoefficient σ)
    P.terminal P.length P.scale (z,7/8)) * Y.inducedMetric data z v w

omit [CompactSpace S] in
theorem exitLapse_pos (z : S) : 0 < P.exitLapse z := mul_pos P.scale_pos (P.second_pos z)

omit [CompactSpace S] in
theorem exitLapse_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ P.exitLapse :=
  contMDiff_const.mul P.second_smooth

omit [CompactSpace S] in
theorem direct_smooth : ContMDiff (𝓡∂ 3) model ∞ (P.direct (a:=a) (b:=b)) :=
  outwardCompactInclusion_smooth (collarLapse P.first P.second P.scale)
    (collarLapse_joint_smooth P.first P.second P.scale P.first_smooth P.second_smooth
      P.first_pos P.second_pos)
    (fun p => (collarLapse_positive P.first P.second P.scale P.scale_pos p).ne')

theorem direct_metric (p : S × Icc a b) (h : 7/8 < (P.direct p).2)
    (v w : SpatialTangent p) :
    (P.outward (a:=a) (b:=b)).metric.inner p v w =
      P.exitLapse (P.direct p).1 ^ 2 * (mfderiv (𝓡∂ 3) model P.direct p v).2 *
          (mfderiv (𝓡∂ 3) model P.direct p w).2 +
        P.exitMetric (P.direct p).1 (mfderiv (𝓡∂ 3) model P.direct p v).1
          (mfderiv (𝓡∂ 3) model P.direct p w).1 := by
  change metricForm Y data (collarLapse P.first P.second P.scale)
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale)
    (P.direct p) (mfderiv (𝓡∂ 3) model P.direct p v) (mfderiv (𝓡∂ 3) model P.direct p w) = _
  have hl : collarLapse P.first P.second P.scale (P.direct p) = P.exitLapse (P.direct p).1 :=
    collarLapse_terminal _ _ _ P.second_pos _ (show 1/2 ≤ (P.direct p).2 by linarith)
  have he := collarFactor_constant_after_terminal P.first P.second (X.seamInitialCoefficient σ)
    P.terminal P.length P.scale P.first_smooth P.second_smooth
    (X.seamInitialCoefficient_smooth σ) P.first_pos P.second_pos (P.direct p).1 h.le
  rw [Prod.mk.eta] at he
  rw [metricForm_apply,hl,he]
  rfl

theorem direct_zero (p : S × Icc a b) (h : 7/8 < (P.direct p).2) :
    (P.outward (a:=a) (b:=b)).secondFundamentalForm p = 0 := by
  ext v w
  simp only [FaceProfile.outward,SmoothInitialData.affineSecondFundamental,
    _root_.add_apply,_root_.smul_apply,smul_eq_mul,zero_mul,add_zero,_root_.zero_apply]
  apply mul_eq_zero_of_right
  change tensorForm Y data (collarLapse P.first P.second P.scale)
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale)
    (collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length)
    (collarCorrection P.terminal P.height P.length P.regularizer)
    (collarDrift (X.signedStabilityDrift σ)) (P.direct p)
    (mfderiv (𝓡∂ 3) model P.direct p v) (mfderiv (𝓡∂ 3) model P.direct p w) = 0
  have hc := collarCoefficient_terminal_zero (X.seamInitialCoefficient σ) P.terminal P.length
    (P.direct p).1 h.le
  have hr := collarCorrection_terminal_zero P.terminal P.height P.length P.regularizer
    (P.direct p).1 h
  have hd := collarDrift_terminal_zero (X.signedStabilityDrift σ) (P.direct p).1
    (show 1/2 ≤ (P.direct p).2 by linarith)
  rw [Prod.mk.eta] at hc hr hd
  rw [tensorForm_apply,hc,hr,hd]
  simp
end FaceProfile

end JSPPenrose.FixedProfileJet.ExhaustionData
