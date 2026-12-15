import JSPPenrose.FrameGerm
import JSPPenrose.PlaneADM

/-! At constant time the spatial metric is the isotropic Schwarzschild metric and the second form vanishes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

local notation "V" => World
local notation "∂ᵥ" => spacePart


variable {x : E} {Y : E → E} {m s r : ℝ}

variable {t : E → ℝ} {N : E → V}

variable {p : E} {γ : ℝ} {P : E → E}

def staticMetric (m : ℝ) : TensorField := fun z => staticFactor (potentialAt m ‖z‖) • 1

def staticFrame (m γ : ℝ) :=
  spaceFrame m γ (fun _ => 0) id (fun _ => 0)

theorem static_tangent (m : ℝ) (i : I) (x : E) :
    paramT m (fun _ => 0) id i x = (0,sizeAt m ‖x‖ • spatialDirection i) := by
  simp [paramT,spacePart]

theorem static_metric (m γ : ℝ) : (staticFrame m γ).metric = staticMetric m := by
  ext x i j
  have he : ⟪spatialDirection i,spatialDirection j⟫ = (1:CovariantTensor) i j := by
    simp [spatialDirection,dot_components,Matrix.one_apply,eq_comm]
  change lor (paramT m (fun _ => 0) id i x) (paramT m (fun _ => 0) id j x) = _
  rw [static_tangent,static_tangent]
  simp only [lor,real_inner_smul_left,real_inner_smul_right,he,staticMetric,Matrix.smul_apply,
    smul_eq_mul,sizeAt,staticFactor]
  ring

theorem static_form (m γ : ℝ) : (staticFrame m γ).form = zeroTensorField := by
  ext x i j
  have eq (k : I) : paramT m (fun _ => 0) id k =
      fun z => ((0:ℝ),sizeAt m ‖z‖ • spatialDirection k) :=
    funext (static_tangent m k)
  have hz : (∂ᵥ i (paramT m (fun _ => 0) id j) x).1 = 0 := by
    rw [eq]
    by_cases hd : DifferentiableAt ℝ (fun z : E => ((0:ℝ),sizeAt m ‖z‖ • spatialDirection j)) x
    · rw [← space_first hd i]
      exact partialDerivative_const i 0 x
    · simp [spacePart,fderiv_zero_of_not_differentiableAt hd]
  simp only [SliceFrame.form,Matrix.of_apply,staticFrame,spaceFrame,paramFrame,spinFrame,
    SliceFrame.cov,shiftNormal,shiftVec,lor,Prod.fst_add,Prod.smul_snd,smul_zero,inner_zero_right,
    hz,spin,static_tangent,zero_mul,add_zero,sub_zero,neg_zero,zeroTensorField,Matrix.zero_apply]

end JSPPenrose.RestCorrection
