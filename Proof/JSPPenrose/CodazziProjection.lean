import JSPPenrose.GaussScalar
import JSPPenrose.SliceTrace

/-! The normal curvature contraction with the convention of the JSP momentum density. -/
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

theorem SliceCompatible.gamma_symm (h : SliceCompatible F x) (c a i : I) :
    coordinateChristoffel F.metric x c a i = coordinateChristoffel F.metric x c i a := by
  rw [h.connection,h.connection,h.torsion a i]

def SliceFrame.mixed (F : SliceFrame) (x : E) (i : I) : ℝ :=
  ∑ a, ∑ b, (F.metric x)⁻¹ a b * (-lor (F.curvature a i b x) (F.normal x))

theorem RegularSlice.codazzi (h : RegularSlice F x) (i : I) :
    F.mixed x i = momentumDensity F.metric F.form x i := by
  rw [momentumDensity,tensorDivergence,h.trace_derivative,SliceFrame.mixed,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub,SliceFrame.curvature,h.twice_swap a i b,lor_sub,
    neg_sub,← neg_sub_neg,h.normal_twice,h.normal_twice]
  have he : (∑ c, coordinateChristoffel F.metric x c i a * F.form x c b) =
      ∑ c, coordinateChristoffel F.metric x c a i * F.form x b c :=
    Finset.sum_congr rfl fun c _ => by rw [h.here.gamma_symm c i a,h.here.symmetry c b]
  rw [he]
  simp_rw [h.here.gamma_symm _ b i,h.here.symmetry i _]
  ring

end JSPPenrose.RestCorrection
