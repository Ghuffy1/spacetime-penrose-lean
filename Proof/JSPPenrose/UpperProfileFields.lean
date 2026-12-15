module

public import JSPPenrose.CoupledUpperFluxSmooth
public import JSPPenrose.UpperJointFluxFields
public import JSPPenrose.DirichletNormalRecovery

/-! Joint flux and source on the upper side of the boundary chart. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection VectorWeakChain

def upperProfileJointFlux (scale : ℝ) (hscale : 0 < scale) (matrix : TensorField)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (pair : SpatialPoint × SpatialPoint) : SpatialPoint :=
  metricViscousProfileFlux scale hscale (fun point => positiveMatrixFrame (matrix point))
    density prescribed viscosity pair.1 pair.2

def upperProfileSource (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : TensorField) (density prescribed : SpatialPoint → ℝ)
    (capillarity : ℝ) (scalar : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  metricProfileSource scale hscale (fun other => positiveMatrixFrame (matrix other))
    density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
    (gradientWithin prescribed (closedUpperHalfSpace normal)) point (gradient scalar point) -
      capillarity * density point * scalar point

end
end JSPPenrose.CoupledWarp
