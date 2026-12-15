import JSPPenrose.FaceProfileLeaves
import JSPPenrose.CompactCollarBoundaryOrientation
import JSPPenrose.TimeExpansionGerm

/-! Negative time is a regular defining function for the native foliation with its prescribed signed expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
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
attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable (P : FaceProfile X σ D η)


open ProductCollar
set_option synthInstance.maxHeartbeats 180000

def nativeTime (p : S × Icc (0:ℝ) 1) : ℝ := -compactTime p

omit [CompactSpace S] in
theorem nativeTime_smooth :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (nativeTime (S:=S)) := compactTime_smooth.neg

theorem FaceProfile.native_unit (p : S × Icc (0:ℝ) 1) :
    P.actual.metric.inner p (-compactNormal (collarLapse P.first P.second P.scale) p)
      (-compactNormal (collarLapse P.first P.second P.scale) p) = 1 := by
  simp only [map_neg, neg_apply, neg_neg]
  exact compactNormal_metric_unit Y data (collarLapse P.first P.second P.scale)
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale)
    (collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length)
    (collarCorrection P.terminal P.height P.length P.regularizer)
    (collarDrift (X.signedStabilityDrift σ))
    (collarLapse_joint_smooth P.first P.second P.scale P.first_smooth P.second_smooth
      P.first_pos P.second_pos)
    (collarFactor_joint_smooth P.first P.second (X.seamInitialCoefficient σ) P.terminal
      P.length P.scale P.first_smooth P.second_smooth (X.seamInitialCoefficient_smooth σ)
      P.first_pos P.second_pos)
    (collarCoefficient_joint_smooth _ _ _ (X.seamInitialCoefficient_smooth σ))
    (collarCorrection_joint_smooth P.terminal P.height P.length P.regularizer
      P.terminal_pos.le P.regularizer_pos)
    (collarDrift_joint_smooth _ (X.signedStabilityDrift_smooth σ))
    (fun p => (collarLapse_positive P.first P.second P.scale P.scale_pos p).ne') p

theorem FaceProfile.native_pair (p : S × Icc (0:ℝ) 1) (v : SpatialTangent p) :
    mvfderiv (I:=𝓡∂ 3) nativeTime p v =
      (collarLapse P.first P.second P.scale (rechartedInclusion p))⁻¹ *
        P.actual.metric.inner p (-compactNormal (collarLapse P.first P.second P.scale) p) v := by
  change mvfderiv (I:=𝓡∂ 3) (-compactTime) p v = _
  rw [mvfderiv_neg,
    _root_.neg_apply, map_neg, neg_apply,mul_neg]
  exact congrArg Neg.neg (compactTime_normal_pairing Y data (collarLapse P.first P.second P.scale)
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale)
    (collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length)
    (collarCorrection P.terminal P.height P.length P.regularizer)
    (collarDrift (X.signedStabilityDrift σ))
    (collarLapse_joint_smooth P.first P.second P.scale P.first_smooth P.second_smooth
      P.first_pos P.second_pos)
    (collarFactor_joint_smooth P.first P.second (X.seamInitialCoefficient σ) P.terminal
      P.length P.scale P.first_smooth P.second_smooth (X.seamInitialCoefficient_smooth σ)
      P.first_pos P.second_pos)
    (collarCoefficient_joint_smooth _ _ _ (X.seamInitialCoefficient_smooth σ))
    (collarCorrection_joint_smooth P.terminal P.height P.length P.regularizer
      P.terminal_pos.le P.regularizer_pos)
    (collarDrift_joint_smooth _ (X.signedStabilityDrift_smooth σ))
    (fun p => (collarLapse_positive P.first P.second P.scale P.scale_pos p).ne') p v)

theorem FaceProfile.native_gradient :
    P.actual.unitGradient nativeTime = -compactNormal (collarLapse P.first P.second P.scale) := by
  funext p
  exact P.actual.unitGradient_eq_of_positive_pairing _ _ _ _
    (inv_pos.mpr (collarLapse_positive P.first P.second P.scale P.scale_pos _))
    (P.native_unit p) (P.native_pair p)

include P in
theorem FaceProfile.native_regular (p : S × Icc (0:ℝ) 1) :
    mvfderiv (I:=𝓡∂ 3) nativeTime p ≠ 0 := by
  have h := P.native_pair p (-compactNormal (collarLapse P.first P.second P.scale) p)
  rw [P.native_unit,mul_one] at h
  intro he
  rw [he,_root_.zero_apply] at h
  exact (inv_pos.mpr (collarLapse_positive P.first P.second P.scale P.scale_pos _)).ne h

theorem FaceProfile.native_level (p : S × Icc (0:ℝ) 1) :
    signedLevel P.actual σ.factor nativeTime p = 0 := by
  have hh (Z : EmbeddedSurface (S × Icc (0:ℝ) 1) S) (z : S)
      (he : Z.nullExpansion P.actual σ (-compactNormal (collarLapse P.first P.second P.scale)) z = 0) :
      signedLevel P.actual σ.factor nativeTime (Z.map z) = 0 := by
    rw [← P.native_gradient,Z.nullExpansion_eq] at he
    simpa only [signedLevel,Z.meanCurvature_unitGradient P.actual z
      nativeTime_smooth.contMDiffAt (P.native_regular (Z.map z)),SmoothInitialData.levelMeanCurvature,
      SmoothInitialData.levelTensorTrace] using he
  rcases p.2.property.1.eq_or_lt with h|h
  · have H := hh (boundarySliceSurface p.2 (.inl h.symm)) p.1
      (P.boundary_expansion p.2 (.inl h.symm) p.1)
    exact H
  rcases p.2.property.2.eq_or_lt with h'|h'
  · have H := hh (boundarySliceSurface p.2 (.inr h')) p.1
      (P.boundary_expansion p.2 (.inr h') p.1)
    exact H
  have H := hh (interiorSliceSurface p.2 h h') p.1 (P.interior_expansion p.2 h h' p.1)
  exact H

end JSPPenrose.FixedProfileJet.ExhaustionData
