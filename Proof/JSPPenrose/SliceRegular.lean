import JSPPenrose.WorldFrame

/-! Local compatibility conditions and the metric product rule for the slice frame. -/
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

structure SliceBasis (F : SliceFrame) (x : E) : Prop where
  unit : lor (F.normal x) (F.normal x) = -1
  orth : ∀ i, lor (F.tangent i x) (F.normal x) = 0
  positive : (F.metric x).PosDef

structure SliceCompatible (F : SliceFrame) (x : E)  : Prop extends SliceBasis F x where
  tangent : ∀ i, ContDiffAt ℝ ∞ (F.tangent i) x
  skew : ∀ i u v, lor (F.spin i x u) v + lor u (F.spin i x v) = 0
  torsion : ∀ i j, F.cov i (F.tangent j) x = F.cov j (F.tangent i) x

structure RegularSlice (F : SliceFrame) (x : E) : Prop where
  compatible : ∀ᶠ y in 𝓝 x, SliceCompatible F y
  normal : ContDiffAt ℝ ∞ F.normal x
  bend : ∀ i j, ContDiffAt ℝ ∞ (F.cov i (F.tangent j)) x

theorem RegularSlice.here (h : RegularSlice F x) : SliceCompatible F x :=
  h.compatible.self_of_nhds

variable {X Y : E → V}

theorem lor_smooth (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y x) :
    ContDiffAt ℝ ∞ (fun z => lor (X z) (Y z)) x :=
  (hX.snd.inner ℝ hY.snd).sub (hX.fst.mul hY.fst)

theorem lor_partial (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (i : I) :
    ∂ₑ i (fun z => lor (X z) (Y z)) x =
      lor (∂ᵥ i X x) (Y x) + lor (X x) (∂ᵥ i Y x) := by
  have hd := (hX.hasFDerivAt.snd.inner ℝ hY.hasFDerivAt.snd).fun_sub
    (hX.hasFDerivAt.fst.fun_mul hY.hasFDerivAt.fst)
  unfold lor partialDerivative spacePart
  rw [hd.fderiv]
  simp [fderivInnerCLM_apply]
  ring

theorem SliceCompatible.product (h : SliceCompatible F x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (i : I) :
    ∂ₑ i (fun z => lor (X z) (Y z)) x =
      lor (F.cov i X x) (Y x) + lor (X x) (F.cov i Y x) := by
  rw [lor_partial hX hY,SliceFrame.cov,SliceFrame.cov,lor_add,lor_add_right]
  linarith only [h.skew i (X x) (Y x)]

theorem SliceCompatible.metric_smooth (h : SliceCompatible F x) :
    ContDiffAt ℝ ∞ F.metric x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => lor_smooth (h.tangent i) (h.tangent j)

theorem RegularSlice.form_smooth (h : RegularSlice F x) : ContDiffAt ℝ ∞ F.form x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (lor_smooth (h.bend i j) h.normal).neg

end JSPPenrose.RestCorrection
