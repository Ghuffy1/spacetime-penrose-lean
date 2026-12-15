import JSPPenrose.SliceCovariant

/-! The second derivative of the moving frame in tangential and normal coordinates. -/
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

variable {F : SliceFrame} {x : E}

theorem RegularSlice.form_diff (h : RegularSlice F x) (j k : I) :
    DifferentiableAt ℝ (fun z => F.form z j k) x :=
  (tensorEntryMap j k).differentiableAt.comp x (h.form_smooth.differentiableAt (by simp))

theorem RegularSlice.gamma_diff (h : RegularSlice F x) (a i j : I) :
    DifferentiableAt ℝ (fun z => coordinateChristoffel F.metric z a i j) x :=
  (h.here.connection_smooth a i j).differentiableAt (by simp)

def SliceFrame.twice (F : SliceFrame) (i j k : I) (x : E) :=
  F.cov i (F.cov j (F.tangent k)) x

def SliceFrame.curvature (F : SliceFrame) (i j k : I) (x : E) :=
  F.twice i j k x - F.twice j i k x

theorem RegularSlice.second (h : RegularSlice F x) (i j k : I) :
    F.twice i j k x =
    (∂ₑ i (fun z => F.form z j k) x • F.normal x + F.form x j k • F.cov i F.normal x) +
    ∑ a, (∂ₑ i (fun z => coordinateChristoffel F.metric z a j k) x • F.tangent a x +
      coordinateChristoffel F.metric x a j k • F.cov i (F.tangent a) x) := by
  let v : E → V := fun z => F.form z j k • F.normal z
  let w : I → E → V := fun a z => coordinateChristoffel F.metric z a j k • F.tangent a z
  have he : F.cov j (F.tangent k) =ᶠ[𝓝 x] fun z => v z + ∑ a, w a z :=
    h.compatible.mono fun _ hz => hz.resolve j k
  have hv : DifferentiableAt ℝ v x := (h.form_diff j k).smul h.normal_diff
  have hw (a : I) : DifferentiableAt ℝ (w a) x :=
    (h.gamma_diff a j k).smul (h.here.tangent_diff a)
  rw [SliceFrame.twice,cov_agree F he,h.here.cov_add hv
    (DifferentiableAt.fun_sum fun a _ => hw a),h.here.cov_sum hw]
  unfold v w
  simp_rw [h.here.cov_smul (h.form_diff j k) h.normal_diff,
    h.here.cov_smul (h.gamma_diff _ j k) (h.here.tangent_diff _)]

theorem RegularSlice.tangent_twice (h : RegularSlice F x) (i j k a : I) :
    F.component x (F.twice i j k x) a =
      F.form x j k * (∑ b, (F.metric x)⁻¹ a b * F.form x i b) +
        (∂ₑ i (fun z => coordinateChristoffel F.metric z a j k) x +
          ∑ b, coordinateChristoffel F.metric x b j k *
            coordinateChristoffel F.metric x a i b) := by
  have hb := h.here.toSliceBasis
  rw [h.second]
  simp only [component_add,component_smul,component_sum,hb.component_normal,hb.component_tangent,
    h.normal_component,← h.here.connection,Matrix.one_apply,Finset.sum_add_distrib]
  simp

theorem RegularSlice.normal_twice (h : RegularSlice F x) (i j k : I) :
    -lor (F.twice i j k x) (F.normal x) =
      ∂ₑ i (fun z => F.form z j k) x +
      ∑ a, coordinateChristoffel F.metric x a j k * F.form x i a := by
  rw [h.second]
  have hb := h.here.toSliceBasis
  simp only [lor_add,lor_sum,lor_smul,hb.unit,hb.orth,h.normal_orth,SliceFrame.form,
    Matrix.of_apply,mul_neg,mul_zero,mul_one,zero_add,add_zero,Finset.sum_neg_distrib]
  abel

end JSPPenrose.RestCorrection
