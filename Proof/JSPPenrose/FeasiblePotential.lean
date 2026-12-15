import JSPPenrose.FeasibleWeight

/-! A smooth strict direction with prescribed normal derivative, two derivatives of decay, and finite ADM flux. -/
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

namespace Feasible
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
local notation "𝓕" => Filter.cocompact E
open BoundaryPoint


structure Potential (e : AsymptoticEnd X) (d : SmoothInitialData X) extends Weight e d where
  φ : X → ℝ
  reg : C∞ φ
  positive : ∀ x, 0 < φ x
  normal : ∀ x : BoundaryPoint X, δ φ x.val (d.boundaryUnitNormal.value x) = -1
  equation : ∀ x, d.laplacian φ x +
    d.regularizedLaplacianSource φ drift regularizer forcing x = 0
  decay : DerivativeDecay 2 1 (φ ∘ e.chart.symm)
  flux : ℝ
  negative : flux < 0
  radial_flux : Tendsto (fun r => coordinateSphereIntegral r
    (radialDerivative (φ ∘ e.chart.symm))) atTop (𝓝 flux)

theorem potential [ConnectedSpace X] (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty) :
    Nonempty (Potential e d) := by
  obtain ⟨A⟩ := weight hd hc
  obtain ⟨f,hf,hp,hn,_,_,hs,hv⟩ :=
    A.toScalarEquationCoefficients.exists_decaying_smooth_positive_solution_with_value_decay hd hc
  have hd₂ := e.second_derivative_decay_of_regularized_equation d A.toScalarEquationCoefficients hd
    A.drift₂ A.reg₂ A.force₂ f hf hv (fun y => by
      have h := hs y
      linarith)
  obtain ⟨c,hc,_,hr⟩ := A.toScalarEquationCoefficients.exists_negative_flux_limits_of_positive_solution
    hd hc f hf hp (hd₂.mono_order (by norm_num)) hs
  exact ⟨A,f,hf,hp,hn,hs,hd₂,c,hc,hr⟩

end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
