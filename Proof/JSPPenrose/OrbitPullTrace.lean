import JSPPenrose.OrbitVolume

/-! Natural transport of divergence and mixed traces under local isometries. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson
open SmoothInitialData SmoothFlow FiberBundle ContinuousLinearMap

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {y : M} {d : SmoothInitialData X} {g : SmoothInitialData M} {i : M → X}
  {U V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
namespace LocalMetric
variable (H : LocalMetric g d i)

open Twist
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "φ" => mfderiv (𝓡∂ 3) (𝓡∂ 3) i

include H


lemma trace {A : SpatialTangent y →L[ℝ] SpatialTangent y}
    {B : SpatialTangent (i y) →L[ℝ] SpatialTangent (i y)}
    (h : ∀ v, φ y (A v) = B (φ y v)) : tr A = tr B := by
  let e := LinearEquiv.ofBijective (φ y).toLinearMap
    ⟨(H.invertible y).injective,(H.invertible y).surjective⟩
  have he : e.conj A.toLinearMap = B.toLinearMap := by
    ext w
    obtain ⟨z,rfl⟩ := e.surjective w
    change e (A (e.symm (e z))) = B (e z)
    rw [e.symm_apply_apply]
    exact h z
  unfold tr
  rw [← he,LinearMap.trace_conj']

lemma divergence (hw : FieldAt W (i y)) :
    g.vectorDivergence (pull i W) y = d.vectorDivergence W (i y) :=
  H.trace (H.connection hw)

lemma product (hv : FieldAt V (i y)) (hw : FieldAt W (i y)) :
    tr ((g.connection (pull i W) y).comp (g.connection (pull i V) y)) =
      tr ((d.connection W (i y)).comp (d.connection V (i y))) := by
  apply H.trace
  intro v
  rw [comp_apply,comp_apply,H.connection hw,H.connection hv]

lemma transport (V : SpatialVectorField X) (hw : FieldAt W (i y)) :
    g.covariantDerivative (pull i V) (pull i W) y =
      pull i (d.covariantDerivative V W) y := by
  apply (H.invertible y).injective
  rw [H.push_pull]
  unfold covariantDerivative
  rw [H.connection hw,H.push_pull]

end LocalMetric
end Robinson
end JSPPenrose.FixedProfileJet.ExhaustionData
