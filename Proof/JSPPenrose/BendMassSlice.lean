import JSPPenrose.BendMassFrame
import JSPPenrose.JointSpacePart

/-! The induced metric, first derivatives and second form extend smoothly in the mass parameter and remain spacelike at mass zero. -/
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

variable {b : Boost} (W : BendWindow b) {x : E}

local notation "U" => ℝ × E
variable {m : ℝ}


theorem BendPoint.metric (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => (W.frame c.1).metric c.2) (m,x) :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    joint_lor (h.tangent W i) (h.tangent W j)

theorem BendPoint.derivative (h : BendPoint m x) (i j k : I) :
    ContDiffAt ℝ ∞ (fun c : U => ∂ₑ i (fun z => (W.frame c.1).metric z j k) c.2) (m,x) :=
  joint_space (f := fun s z => (W.frame s).metric z j k)
    (joint_lor (h.tangent W j) (h.tangent W k)) i

theorem BendPoint.bend (h : BendPoint m x) (i j : I) :
    ContDiffAt ℝ ∞ (fun c : U =>
      (W.frame c.1).cov i ((W.frame c.1).tangent j) c.2) (m,x) :=
  (joint_space (f := fun s => (W.frame s).tangent j) (h.tangent W j) i).add
    (joint_spin (h.time_field W) (h.space_field W) (h.tangent W i) (h.tangent W j))

theorem BendPoint.form (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => (W.frame c.1).form c.2) (m,x) :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (joint_lor (h.bend W i j) (h.unit W)).neg

theorem BendPoint.positive (h : BendPoint m x) : ((W.frame m).metric x).PosDef := by
  rcases h.nonneg.eq_or_lt with he|he
  · subst m
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      simp only [Matrix.conjTranspose_apply,star_trivial,SliceFrame.metric,Matrix.of_apply]
      exact lor_comm _ _
    intro v hv
    rw [normForm_matrix,BendWindow.frame,spaceFrame,param_quadratic]
    have hs := (W.slope h.pos).strict (v := WithLp.toLp 2 v) (fun e => hv (congrArg WithLp.ofLp e))
    simp only [sizeAt,lapseAt,staticLapse,potentialAt,zero_div,zero_mul,add_zero,sub_zero,
      one_pow,div_one,one_mul,sub_pos]
    rw [← sq_abs (fderiv ℝ W.time x _)]
    exact (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hs
  · exact (W.regular he h.exterior).here.positive

end JSPPenrose.RestCorrection
