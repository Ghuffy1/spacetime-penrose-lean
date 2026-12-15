import JSPPenrose.VariationShift
import JSPPenrose.StationaryAdjoint
import JSPPenrose.OrbitWeighted

/-! Smooth Ricci evaluations and symmetry of the Hessian up to the edge of the slice. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

open ContinuousLinearMap
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 105000

namespace MetricTest
variable {U Z : SpatialVectorField X}


omit [T2Space X] in
lemma regular_ricci (d : SmoothInitialData X) (h : Regular V) (k : Regular W) :
    C∞ (fun x => d.ricciValue x (V x) (W x)) := by
  intro x
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : X → Type _) x
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hx : x ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ x
  have hdomain := trivialization.open_baseSet
  let : RiemannianBundle (SpatialTangent : X → Type _) :=
    ⟨d.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : X → Type _) :=
    ⟨d.metric.inner, d.metric.contMDiff, fun _ _ _ => rfl⟩
  have hcurvature (a : SpatialIndex) := d.riemannEvaluation_smoothAt_on hdomain hx
    (hframe.contMDiffOn a) (k.contMDiffOn) (h.contMDiffOn)
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun a _ =>
    ContMDiffAt.sum (t := Finset.univ) fun c _ =>
      (d.frameInverseGram_smoothAt hframe hdomain hx a c).mul
        ((hcurvature a).inner_bundle (hframe.contMDiffAt hdomain hx c))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hdomain.mem_nhds hx] with y hy
  exact d.ricciTensor_eq_frameSum hframe hy (V y) (W y)

omit [T2Space X] in
lemma hess_symmetric (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W)
    (x : X) : d.hessianTensor f x (V x) (W x) = d.hessianTensor f x (W x) (V x) := by
  have hc (U Z : SpatialVectorField X) (hu : Regular U) (hz : Regular Z) :
      C∞ (fun y => d.hessianTensor f y (U y) (Z y)) :=
    fun y => d.hessianTensor_pairing_smooth (hf y) (hu y) (hz y)
  exact closure_minimal (s := (𝓡∂ 3).interior X)
    (fun y hy => Orbit.hessian_flip hf d hy (V y) (W y))
    (isClosed_eq (hc _ _ h k).continuous (hc _ _ k h).continuous) (manifoldInterior_dense x)

end MetricTest
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
