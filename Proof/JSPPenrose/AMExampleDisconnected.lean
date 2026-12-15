import JSPPenrose.AMExampleMetric

/-! A second realization of the prescribed base, containing a nonempty compact flat component disjoint from its single exterior region. -/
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

namespace Joined

def exteriorChart : OpenPartialHomeomorph X V where
  toFun := pos
  invFun := Sum.inl ∘ Solid.back
  source := Sum.inl '' (Solid.chart.source)
  target := Solid.chart.target
  map_source' := by
    rintro _ ⟨p,hp,rfl⟩
    exact Solid.chart.map_source hp
  map_target' z hz := ⟨_, Solid.chart.map_target hz, rfl⟩
  left_inv' := by
    rintro _ ⟨p,hp,rfl⟩
    exact congrArg Sum.inl (Solid.chart.left_inv hp)
  right_inv' z hz := Solid.chart.right_inv hz
  open_source := isOpenMap_inl _ Solid.chart.open_source
  open_target := Solid.chart.open_target
  continuousOn_toFun := pos_smooth.continuous.continuousOn
  continuousOn_invFun := continuous_inl.comp_continuousOn Solid.back_smooth.continuousOn

def asymptotic : AsymptoticEnd X where
  compactSet := (I₃).boundary X ∪ Cᶜ
  compactSet_isCompact := compact_bd.union compact_extra
  boundary_subset := subset_union_left
  radius := 1
  radius_pos := one_pos
  chart := exteriorChart
  chart_source := by
    change Sum.inl '' Solid.chart.source = ((I₃).boundary X ∪ Cᶜ)ᶜ
    have hs : Solid.chart.source = ((I₃).boundary Solid.Exterior)ᶜ :=
      Solid.endChart.chart_source
    rw [hs,bd]
    ext p
    cases p <;> simp [C]
  chart_target := rfl
  chart_smooth := pos_smooth.contMDiffOn
  inverse_smooth := ContMDiff.inl.comp_contMDiffOn Solid.back_smooth

def base : Base X where
  flat := flat
  e := asymptotic
  C := C
  x := pos
  clopen := isClopen_range_inl
  rad := rfl
  core := rfl
  chart := fun _ _ => rfl
  regular := pos_smooth
  proper := proper
  bij := bij
  boundary := boundary
  other := other
  timeSymmetric _ := rfl
  inner := inner
  localFlat := localFlat

theorem base_extra : base.Cᶜ.Nonempty :=
  ⟨Sum.inr 0,show Sum.inr (0:Torus.Space) ∉ C by simp [C]⟩

theorem disconnected_example :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : ChartedSpace H₃ X) (_ : IsManifold I₃ ∞ X) (B : Base X), B.Cᶜ.Nonempty :=
  ⟨X,inferInstance,inferInstance,inferInstance,inferInstance,base,base_extra⟩

end Joined

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
