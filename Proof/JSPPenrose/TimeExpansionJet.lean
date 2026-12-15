import JSPPenrose.FullMetricFiniteActualData
import JSPPenrose.TraceIntrinsicExpansion
import JSPPenrose.BlendCompactWeights

/-! The expansion of a time level in terms of the metric, its first derivatives and the trace-reversed momentum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Matrix AsymptoticEnd EllipticPdes.Sobolev CompactFlatHessian
open CollarCoordinates CollarConstraint Exterior
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {G K : TensorField} {y : SpatialPoint} {s : ℝ}
variable {g P : CovariantTensor} {A B : SpatialIndex → CovariantTensor}

def timeAxis : CartesianPoint := Pi.single 0 1

theorem timeAxis_ne_zero : timeAxis ≠ 0 := by
  intro h
  simpa [timeAxis] using congrFun h 0

theorem time_partial (i : SpatialIndex) :
    partialDerivative i (fun z : SpatialPoint => z 0) = fun _ => timeAxis i := by
  funext z
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)) z (spatialDirection i) = _
  rw [ContinuousLinearMap.fderiv]
  change (spatialDirection i) 0 = _
  simp [spatialDirection,timeAxis,Pi.single_apply,eq_comm]

theorem time_grad (y : SpatialPoint) : grad (fun z => z 0) y = timeAxis :=
  funext fun i => congrFun (time_partial i) y

def timeHessian (g : CovariantTensor) (A : SpatialIndex → CovariantTensor) :
    CovariantTensor := Matrix.of fun i j => -metricChristoffelJet g A 0 i j

theorem time_hessian (G : TensorField) (y : SpatialPoint) :
    coordinateHessian G (fun z => z 0) y =
    timeHessian (G y) (fun i => tensorPartialDerivative i G y) := by
  ext i j
  simp only [coordinateHessian,time_partial,timeAxis,Pi.single_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [show partialDerivative i (fun _ => if j = 0 then (1:ℝ) else 0) y = 0 by
        unfold partialDerivative; rw [show fderiv ℝ (fun _ : SpatialPoint => if j = 0 then (1:ℝ) else 0) y = 0 from
          (hasFDerivAt_const _ _).fderiv]; rfl,zero_sub]
  rfl

def timeExpansion (s : ℝ) (g : CovariantTensor) (A : SpatialIndex → CovariantTensor)
    (P : CovariantTensor) :=
  tangentialValue g⁻¹ (s • fullReconstructedTensor g P) timeAxis (timeHessian g A) 0 0

theorem timeExpansion_actual (s : ℝ) (G P : TensorField) (y : SpatialPoint) :
    levelTest G (fullInverseTraceReversal G P) s (fun z => z 0) y =
      timeExpansion s (G y) (fun i => tensorPartialDerivative i G y) (P y) := by
  rw [levelTest,time_grad,time_hessian]
  rfl

theorem time_axis_normalized (hg : g.PosDef)
    (hn : ∀ i, g 0 i = if i = 0 then 1 else 0) :
    g⁻¹ *ᵥ timeAxis = timeAxis := by
  have h : g *ᵥ timeAxis = timeAxis := by
    rw [timeAxis, Matrix.mulVec_single_one]
    funext i
    change g i 0 = timeAxis i
    have hs : g i 0 = g 0 i := by simpa using hg.isHermitian.apply 0 i
    rw [hs,hn,timeAxis,Pi.single_apply]
  calc
    _ = g⁻¹ *ᵥ (g *ᵥ timeAxis) := by rw [h]
    _ = _ := by rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),one_mulVec]

theorem time_square_one (hg : g.PosDef)
    (hn : ∀ i, g 0 i = if i = 0 then 1 else 0) :
    covSquare g⁻¹ timeAxis = 1 := by
  rw [covSquare,time_axis_normalized hg hn]
  simp [timeAxis,dotProduct,Pi.single_apply]

end JSPPenrose.FixedProfileJet.ExhaustionData
