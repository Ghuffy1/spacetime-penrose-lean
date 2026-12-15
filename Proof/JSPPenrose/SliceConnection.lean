import JSPPenrose.SliceProjection
import JSPPenrose.ConnectionDecay

/-! Christoffel and normal components of the spacetime connection in the induced basis. -/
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

theorem SliceCompatible.tangent_diff (h : SliceCompatible F x) (i : I) :
    DifferentiableAt ℝ (F.tangent i) x := (h.tangent i).differentiableAt (by simp)

theorem SliceCompatible.derivative (h : SliceCompatible F x) (i j k : I) :
    ∂ₑ i (fun z => F.metric z j k) x =
      lor (F.cov i (F.tangent j) x) (F.tangent k x) +
      lor (F.cov i (F.tangent k) x) (F.tangent j x) := by
  rw [lor_comm (F.cov i (F.tangent k) x)]
  exact h.product (h.tangent_diff _) (h.tangent_diff _) i

theorem SliceCompatible.connection (h : SliceCompatible F x) (a i j : I) :
    coordinateChristoffel F.metric x a i j =
      F.component x (F.cov i (F.tangent j) x) a := by
  rw [coordinateChristoffel,SliceFrame.component,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.derivative,h.derivative,h.derivative,h.torsion i k,h.torsion j i,h.torsion j k]
  ring

theorem SliceCompatible.connection_smooth (h : SliceCompatible F x) (a i j : I) :
    ContDiffAt ℝ ∞ (fun z => coordinateChristoffel F.metric z a i j) x :=
  contDiffAt_coordinateChristoffel h.metric_smooth h.positive.det_pos.ne' a i j

theorem SliceCompatible.symmetry (h : SliceCompatible F x) (i j : I) :
    F.form x i j = F.form x j i := by
  simp only [SliceFrame.form,Matrix.of_apply,h.torsion i j]

theorem SliceCompatible.resolve (h : SliceCompatible F x) (i j : I) :
    F.cov i (F.tangent j) x =
      F.form x i j • F.normal x +
        ∑ k, coordinateChristoffel F.metric x k i j • F.tangent k x := by
  simp_rw [h.connection]
  exact h.toSliceBasis.resolve _

theorem RegularSlice.normal_diff (h : RegularSlice F x) :
    DifferentiableAt ℝ F.normal x := h.normal.differentiableAt (by simp)

theorem RegularSlice.normal_orth (h : RegularSlice F x) (i : I) :
    lor (F.cov i F.normal x) (F.normal x) = 0 := by
  have he : (fun z => lor (F.normal z) (F.normal z)) =ᶠ[𝓝 x] fun _ => (-1:ℝ) :=
    h.compatible.mono fun _ hy => hy.unit
  have ht := partialDerivative_congr he i
  rw [h.here.product h.normal_diff h.normal_diff,partialDerivative_const,lor_comm (F.normal x)]
    at ht
  linarith

theorem RegularSlice.normal_entry (h : RegularSlice F x) (i j : I) :
    lor (F.cov i F.normal x) (F.tangent j x) = F.form x i j := by
  have he : (fun z => lor (F.normal z) (F.tangent j z)) =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    h.compatible.mono fun _ hy => hy.toSliceBasis.ortho j
  have ht := partialDerivative_congr he i
  rw [h.here.product h.normal_diff (h.here.tangent_diff j),partialDerivative_const,
    lor_comm (F.normal x)] at ht
  exact eq_neg_of_add_eq_zero_left ht

theorem RegularSlice.normal_component (h : RegularSlice F x) (i k : I) :
    F.component x (F.cov i F.normal x) k =
      ∑ j, (F.metric x)⁻¹ k j * F.form x i j := by
  simp only [SliceFrame.component,h.normal_entry]

end JSPPenrose.RestCorrection
