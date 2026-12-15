import JSPPenrose.FaceProfileSeam
import JSPPenrose.FaceProfileSigns
import JSPPenrose.CompactCollarMeanCurvature

/-! The signed expansion of every collar slice for the physical tensor, including both ends, and minimality at the terminal boundary. -/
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
attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable (P : FaceProfile X σ D η)

theorem FaceProfile.interior_expansion (time : Icc (0:ℝ) 1)
    (hleft : 0 < time.val) (hright : time.val < 1) (point : S) :
    (ProductCollar.interiorSliceSurface time hleft hright).nullExpansion P.actual σ
      (-ProductCollar.compactNormal (collarLapse P.first P.second P.scale)) point = 0 := by
  let lapse := collarLapse P.first P.second P.scale
  have hlapse := collarLapse_joint_smooth P.first P.second P.scale P.first_smooth P.second_smooth P.first_pos P.second_pos
  have hpositive := fun pair => (collarLapse_positive P.first P.second P.scale P.scale_pos pair).ne'
  change (ProductCollar.interiorSliceSurface time hleft hright).nullExpansion (P.auxiliary.affineSecondFundamental (-σ.factor) 0) σ
    (-ProductCollar.compactNormal lapse) point = 0
  rw [opposite_signed_expansion _ point
    ((ProductCollar.compactNormal_smooth lapse hlapse hpositive).contMDiffAt.mdifferentiableAt (by simp)),
    neg_eq_zero]
  exact ProductCollar.interiorSlice_futureExpansion_zero Y data lapse
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale)
    (collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length)
    (collarCorrection P.terminal P.height P.length P.regularizer) (collarDrift (X.signedStabilityDrift σ))
    hlapse
    (collarFactor_joint_smooth P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale
      P.first_smooth P.second_smooth (X.seamInitialCoefficient_smooth σ) P.first_pos P.second_pos)
    (collarCoefficient_joint_smooth (X.seamInitialCoefficient σ) P.terminal P.length
      (X.seamInitialCoefficient_smooth σ))
    (collarCorrection_joint_smooth P.terminal P.height P.length P.regularizer P.terminal_pos.le P.regularizer_pos)
    (collarDrift_joint_smooth (X.signedStabilityDrift σ) (X.signedStabilityDrift_smooth σ))
    hpositive time hleft hright point (by
      have h := (collarFactor_time_derivative P.first P.second (X.seamInitialCoefficient σ)
        P.terminal P.length P.scale P.first_smooth P.second_smooth (X.seamInitialCoefficient_smooth σ)
        P.first_pos P.second_pos point time.val).deriv
      simpa only [neg_mul] using h)

theorem FaceProfile.boundary_expansion (time : Icc (0:ℝ) 1)
    (htime : time.val = 0 ∨ time.val = 1) (point : S) :
    (ProductCollar.boundarySliceSurface time htime).nullExpansion P.actual σ
      (-ProductCollar.compactNormal (collarLapse P.first P.second P.scale)) point = 0 := by
  let lapse := collarLapse P.first P.second P.scale
  have hlapse := collarLapse_joint_smooth P.first P.second P.scale P.first_smooth P.second_smooth P.first_pos P.second_pos
  have hpositive := fun pair => (collarLapse_positive P.first P.second P.scale P.scale_pos pair).ne'
  change (ProductCollar.boundarySliceSurface time htime).nullExpansion (P.auxiliary.affineSecondFundamental (-σ.factor) 0) σ
    (-ProductCollar.compactNormal lapse) point = 0
  rw [opposite_signed_expansion _ point
    ((ProductCollar.compactNormal_smooth lapse hlapse hpositive).contMDiffAt.mdifferentiableAt (by simp)),
    neg_eq_zero]
  exact ProductCollar.boundarySlice_futureExpansion_zero Y data lapse
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale)
    (collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length)
    (collarCorrection P.terminal P.height P.length P.regularizer) (collarDrift (X.signedStabilityDrift σ))
    hlapse
    (collarFactor_joint_smooth P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale
      P.first_smooth P.second_smooth (X.seamInitialCoefficient_smooth σ) P.first_pos P.second_pos)
    (collarCoefficient_joint_smooth (X.seamInitialCoefficient σ) P.terminal P.length
      (X.seamInitialCoefficient_smooth σ))
    (collarCorrection_joint_smooth P.terminal P.height P.length P.regularizer P.terminal_pos.le P.regularizer_pos)
    (collarDrift_joint_smooth (X.signedStabilityDrift σ) (X.signedStabilityDrift_smooth σ))
    hpositive time htime point (fun other => by
      have h := (collarFactor_time_derivative P.first P.second (X.seamInitialCoefficient σ)
        P.terminal P.length P.scale P.first_smooth P.second_smooth (X.seamInitialCoefficient_smooth σ)
        P.first_pos P.second_pos point other.val).deriv
      simpa only [neg_mul] using h)

theorem FaceProfile.terminal_minimal (point : S) :
    let time : Icc (0:ℝ) 1 := ⟨1,by norm_num⟩
    (ProductCollar.boundarySliceSurface time (Or.inr rfl)).meanCurvature P.actual
      (-ProductCollar.compactNormal (collarLapse P.first P.second P.scale)) point = 0 := by
  let time : Icc (0:ℝ) 1 := ⟨1,by norm_num⟩
  have h := P.boundary_expansion time (Or.inr rfl) point
  rw [expansion_eq_mean_if_zero _ _ (P.terminal_zero _ (by change (7:ℝ)/8 < 1; norm_num))] at h
  exact h

end JSPPenrose.FixedProfileJet.ExhaustionData
