import JSPPenrose.MixedPolar
import JSPPenrose.NormalizeSupport

/-! Uniqueness of the two ADM derivatives used in the separation argument. -/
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

variable {e : AsymptoticEnd X}
open Normalization RestCorrection
open scoped RealInnerProductSpace
namespace Velocity.Mixed
open Directions Feasible Parallel FarField Bornology
local notation "E" => SpatialPoint
local notation "𝓕" => cocompact SpatialPoint
local notation "χ" => e.chart.symm
local notation "𝐶" => e.toSmoothCoordinateChart
variable {A L A' L' : Operator X} {V₁ V₂ : SpatialVectorField X}
    {p p' : E} {Z : Dyads X} {k : ℝ}

open AsymptoticEnd
variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}
    {β : Boost}

omit [T2Space X]

lemma unique_price {D : SmoothInitialData X} {r a b : ℝ} (hr : r ≠ 0)
    {Q S : ADMCharges (e.metricInCoordinates D) (e.tensorInCoordinates D)}
    (h : supportEnergy β Q = supportEnergy β q + r * a)
    (k : supportEnergy β S = supportEnergy β q + r * b) : a = b := by
  have he : supportEnergy β Q = supportEnergy β S := by
    rw [supportEnergy,supportEnergy,Q.energy_unique S,Q.momentum_unique S]
  exact mul_left_cancel₀ hr (add_left_cancel (h.symm.trans (he.trans k)))

lemma price_scalar (hd : e.HasRequiredDecay d) (h : Scalar e f coulomb)
    (hp : ExactPath e β d q (scalarPath d f h.smooth) k) : k = β.γ * 2 := by
  obtain ⟨s,⟨D,Q,⟨hs,rfl⟩,hQ⟩,hs'⟩ := ((hp.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)).exists
  obtain ⟨S,he,hm⟩ := h.charges hd q s hs
  apply unique_price (Q:=Q) (S:=S) (ne_of_gt (show 0 < s from hs')) hQ
  rw [supportEnergy,supportEnergy,he,hm]
  ring

lemma price_momentum (h : Dyads.Matches e d Z p)
    (hp : ExactPath e β d q (fun s D => D = Z.family d s) k) :
    k = ⟪-β.p,(1/2:ℝ) • p⟫ := by
  obtain ⟨s,⟨D,Q,rfl,hQ⟩,hs'⟩ := ((hp.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)).exists
  obtain ⟨S,he,hm⟩ := Dyads.charges h q s
  apply unique_price (Q:=Q) (S:=S) (ne_of_gt (show 0 < s from hs')) hQ
  rw [supportEnergy,supportEnergy,he,hm,inner_add_right,real_inner_smul_right]
  ring

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
