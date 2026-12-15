import JSPPenrose.NullSlabMomentum
import JSPPenrose.NullStationarity
import JSPPenrose.AMOuterNullRigidity
import JSPPenrose.BrayNullElectric
import JSPPenrose.BrayNullCodazzi

/-! Equality in a null supporting direction forces zero energy and a parallel null vector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open Twist Moments.Velocity.Mixed SmoothFlow
open scoped RealInnerProductSpace
local notation "E" => SpatialPoint
local notation "𝐶" => e.toSmoothCoordinateChart
variable {w : SpatialPoint}

structure EmptyData (d : SmoothInitialData X) (e : AsymptoticEnd X) : Prop where
  complete : d.IsComplete
  decay : e.HasRequiredDecay d
  integrable : d.HasIntegrableConstraints
  core : e.compactSet.Nonempty
  dominant : d.SatisfiesDominantEnergyCondition
  empty : (𝓡∂ 3).boundary X = ∅

namespace EmptyData
variable (S : EmptyData d e)
include S

omit [ConnectedSpace X] in
lemma all_interior (x : X) : (𝓡∂ 3).IsInteriorPoint x :=
  ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    (fun hx => (show x ∈ (∅ : Set X) from S.empty.subset hx).elim)

lemma energy_bound (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) :
    ‖q.momentum‖ ≤ q.energy :=
  positive S.empty S.core d q S.complete S.decay S.integrable S.dominant

theorem support (hw : ‖w‖ = 1) (hs : q.energy + ⟪w,q.momentum⟫ = 0) :
    q.energy = 0 ∧ ∃ R : Potentials d, (∀ x, 0 < R.u x) ∧
      (∀ x, d.gradient R.u x = -(shape d x (R.Y x))) ∧
      (∀ x v, d.connection R.Y x v = -(R.u x • shape d x v)) ∧
      Falloff (R.u ∘ e.chart.symm) 1 ∧ Falloff (𝐶.vectorInCoordinates R.Y) w := by
  have h : Twist.End e d := ⟨S.decay,S.core⟩
  obtain ⟨R,H,hu,hl,hy⟩ := Light.stationary (-w) S.complete S.decay S.integrable S.core
    S.dominant S.empty (by rw [norm_neg,hw]) (q:=q) (by rwa [neg_neg])
  rw [neg_neg] at hy
  obtain ⟨hN,hV⟩ := null_rigidity h H hu hl hy (by rw [hw];ring) S.empty
  have he := null_electric h H hV hN hu hl hy S.all_interior
  obtain ⟨hdU,hdY⟩ := null_derivatives hV hu he
  have hx := Slab.momentum q S.decay S.integrable hy hw
    (fun _ _ _ ha hb c => transverse_codazzi hdU hdY hN hu H.active ha hb c)
  exact ⟨by rwa [hx,add_zero] at hs,R,hu,hdU,hdY,hl,hy⟩

end EmptyData
end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
