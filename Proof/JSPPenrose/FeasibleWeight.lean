import JSPPenrose.MomentRigidity
import JSPPenrose.ActualConformalFamily
import JSPPenrose.ExteriorRadialBarrier

/-! Strict conformal coefficients with a fixed radial forcing on the end and exponent below one half. -/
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

structure Weight (e : AsymptoticEnd X) (d : SmoothInitialData X) extends ScalarEquationCoefficients e d where
  small : delta < 1/2
  radial : ∃ L : ℝ, ∀ z : E, L < ‖z‖ →
    forcing (e.chart.symm z) = euclideanDecayWeight (3+delta) z
  drift₂ : DerivativeDecay 2 (1+beta) (drift ∘ e.chart.symm)
  reg₂ : DerivativeDecay 2 2 (regularizer ∘ e.chart.symm)
  force₂ : DerivativeDecay 2 (3+delta) (forcing ∘ e.chart.symm)

theorem weight [ConnectedSpace X] (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty) :
    Nonempty (Weight e d) := by
  obtain ⟨A,ha,hb,_⟩ := e.exists_scalarEquationCoefficients_with_derivative_decay d hd hc
  let t := min A.delta (1/4)
  have ht : 0 < t := lt_min A.delta_pos (by norm_num)
  have h₁ : t < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have h₂ : t < A.beta := (min_le_left _ _).trans_lt A.delta_lt_beta
  have hn : 0 ≤ 3+t := by linarith
  obtain ⟨w,hw,hp,L,_,_,hl⟩ := e.exists_smooth_positive_radial_weight d hd (3+t) hn
  have hh : DerivativeDecay 2 (3+t) (w ∘ e.chart.symm) :=
    (euclideanDecayWeight_derivativeDecay _ hn).congr_tail L fun y h => (hl y h).symm
  let B : ScalarEquationCoefficients e d :=
    { A with
      delta := t
      delta_pos := ht
      delta_lt_beta := h₂
      delta_lt_one := by linarith
      forcing := w
      forcing_smooth := hw
      forcing_pos := fun y => (hp y).1
      forcing_decay := hh.mono_order (by norm_num) }
  exact ⟨B,h₁,⟨L,hl⟩,ha,hb,hh⟩

end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
