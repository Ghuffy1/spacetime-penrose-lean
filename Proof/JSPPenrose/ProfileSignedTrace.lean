import JSPPenrose.ProfileOffsetFamily

/-! Only one sign of the trace can grow with the normal correction. At the seam the correction vanishes. -/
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

open CoupledWarp ProfileHomotopy SmoothCoordinateChart
open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
open CompactFlatHessian IntrinsicFixedProfileSecondMap
open EmbeddedSurface RestCorrection
variable {X : Y.UnitNormalField data} {D η ζ α : ℝ}
  {e₀ : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ} {y : SpatialPoint}
set_option maxHeartbeats 500000

variable [CompactSpace S]
attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth
open EmbeddedSurface.UnitNormalField ProductCollar
variable (P : FaceProfile X σ D η)
set_option synthInstance.maxHeartbeats 180000

open CollarConstraint

theorem FaceProfile.trace_initial (p : S × Icc (0:ℝ) 1) (hp : p.2.val = 0) :
    σ.factor * traceValue P.actual p = -(3 * X.seamInitialCoefficient σ p.1) := by
  rw [P.native_trace,hp]
  unfold collarCoefficient collarCorrection
  rw [fullCoefficient_initial,fullCorrection_first_interval _ _ _ _ _ (by norm_num),
    initialCorrection_zero_before_half _ _ _ P.length_pos (half_pos P.length_pos).le,zero_div,add_zero]

omit [CompactSpace S] in
theorem FaceProfile.extra_nonneg (p : S × Icc (0:ℝ) 1) :
    0 ≤ normalExtra P.first P.second P.terminal P.height P.length P.regularizer P.scale p := by
  apply div_nonneg _ (collarLapse_positive P.first P.second P.scale P.scale_pos _).le
  unfold collarCorrection fullCorrection initialCorrection
  exact add_nonneg (mul_nonneg (mul_nonneg P.height_pos.le (Real.smoothTransition.nonneg _))
    (correctionTaper_nonnegative _)) (terminalCorrection_nonnegative _ _ _ P.terminal_pos.le
      P.regularizer_pos)

theorem FaceProfile.trace_range (p : S × Icc (0:ℝ) 1) {A : ℝ} (hA : 0 ≤ A)
    (h : -A ≤ X.seamInitialCoefficient σ p.1) :
    -(3*P.terminal + normalExtra P.first P.second P.terminal P.height P.length P.regularizer P.scale p)
        ≤ σ.factor * traceValue P.actual p ∧
      σ.factor * traceValue P.actual p ≤ 3*A := by
  let a := X.seamInitialCoefficient σ p.1
  let v := initialCoefficient a P.terminal P.length p.2.val
  have ht : a ≤ P.terminal := by
    have h₀ : 1 ≤ P.terminal - a := (P.end_bounds _).1
    linarith
  have hf : -A ≤ v ∧ v ≤ P.terminal :=
    let hv := initialCoefficient_range _ _ _ _ P.length_pos p.2.property.1 ht
    ⟨h.trans hv.1,hv.2⟩
  let w := terminalCoefficient 1 p.2.val
  have hw : 0 ≤ w := terminalCoefficient_nonnegative _ _ zero_le_one
  have hw' : w ≤ 1 := by
    unfold w terminalCoefficient
    rw [one_mul]
    exact Real.smoothTransition.le_one _
  have hv : -A ≤ v*w := (show -A ≤ -A*w by nlinarith only [mul_le_of_le_one_right hA hw']).trans
    (mul_le_mul_of_nonneg_right hf.1 hw)
  have hv' := (mul_le_mul_of_nonneg_right hf.2 hw).trans
    (mul_le_of_le_one_right P.terminal_pos.le hw')
  rw [P.native_trace]
  let E := normalExtra P.first P.second P.terminal P.height P.length P.regularizer P.scale p
  have he : 0 ≤ E := P.extra_nonneg p
  change -(3*P.terminal+E) ≤ -(3*(v*w)+E) ∧ -(3*(v*w)+E) ≤ 3*A
  constructor <;> linarith only [he,hv,hv']

end JSPPenrose.FixedProfileJet.ExhaustionData
