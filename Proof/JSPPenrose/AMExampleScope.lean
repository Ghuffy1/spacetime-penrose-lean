import JSPPenrose.AMExampleDisconnected
import JSPPenrose.AMExampleOneEnd

/-! Both examples have exactly one topological end. The two summands of the second one form complementary connected clopen components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

theorem Solid.scope :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (_ : ChartedSpace H₃ X) (_ : IsManifold I₃ ∞ X) (B : Base X),
      B.C = univ ∧ HasOneEnd X :=
  ⟨Solid.Exterior,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Solid.base,Solid.base_full,Solid.base.hasOneEnd⟩

namespace Joined

theorem main_connected : IsConnected base.C :=
  isConnected_range (continuous_inl : Continuous (Sum.inl : Solid.Exterior → X))

theorem extra_connected : IsConnected base.Cᶜ := by
  letI : ConnectedSpace Torus.Space :=
    Torus.onto.connectedSpace Torus.covering.isLocalHomeomorph.continuous
  change IsConnected (range (Sum.inl : Solid.Exterior → X))ᶜ
  rw [compl_range_inl]
  exact isConnected_range continuous_inr

theorem not_connected : ¬ ConnectedSpace X := by
  intro h
  have he := base.clopen.eq_univ main_connected.nonempty
  obtain ⟨x,hx⟩ := base_extra
  exact hx (he.symm.subset (mem_univ _))

theorem scope :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : ChartedSpace H₃ X) (_ : IsManifold I₃ ∞ X) (B : Base X),
      HasOneEnd X ∧ ¬ ConnectedSpace X ∧ IsConnected B.C ∧
      IsConnected B.Cᶜ ∧ IsCompact B.Cᶜ :=
  ⟨X,inferInstance,inferInstance,inferInstance,inferInstance,base,
    base.hasOneEnd,not_connected,main_connected,extra_connected,compact_extra⟩

end Joined

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
