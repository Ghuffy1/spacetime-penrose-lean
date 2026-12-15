import JSPPenrose.ChartSource

/-! The intrinsic source at a chart point depends only on the local representatives of the two fields and conformal factor. -/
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


variable {g k G K : TensorField} {x : E} {u v : E → ℝ}

theorem source_germ (hg : g =ᶠ[𝓝 x] G) (hk : k x = K x) (hu : u =ᶠ[𝓝 x] v) :
    coordinateSource g k u x = coordinateSource G K v x := by
  have hd (i j : I) : ∂ₑ i (∂ₑ j u) x = ∂ₑ i (∂ₑ j v) x :=
    partialDerivative_congr (hu.eventuallyEq_nhds.mono fun _ hz => partialDerivative_congr hz j) i
  have hm (i j : I) : (fun z => g z i j) =ᶠ[𝓝 x] fun z => G z i j :=
    hg.mono fun _ hz => congrArg (fun A : CovariantTensor => A i j) hz
  simp only [coordinateSource,formCost,formGradient,coordinateGradient,coordinateLaplacian,
    tensorTrace,coordinateHessian,coordinateChristoffel,hg.eq_of_nhds,hk,hd,
    partialDerivative_congr hu,partialDerivative_congr (hm _ _)]

theorem source_constant (g k : TensorField) (c : ℝ) (x : E) :
    coordinateSource g k (fun _ => c) x = 0 := by
  have hh (j : I) : ∂ₑ j (fun _ => c) = fun _ => 0 :=
    funext fun z => partialDerivative_const j c z
  simp [coordinateSource,formCost,formGradient,coordinateGradient,coordinateLaplacian,
    tensorTrace,coordinateHessian,hh]

end JSPPenrose.RestCorrection
