import JSPPenrose.AMExampleEnd
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Covering.Quotient

/-! The quotient of Euclidean three-space by its standard integer lattice is compact and its local lift coordinates differ by translations. -/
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

namespace Torus

open Topology

abbrev lattice : Submodule ℤ V :=
  Submodule.span ℤ (range (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis)

abbrev Space := V ⧸ lattice.toAddSubgroup

def proj : V →+ Space := QuotientAddGroup.mk' lattice.toAddSubgroup

lemma covering : IsAddQuotientCoveringMap proj lattice.toAddSubgroup :=
  AddSubgroup.isAddQuotientCoveringMap_of_comm _ ⟨inferInstanceAs (DiscreteTopology lattice)⟩

lemma onto : Function.Surjective proj := covering.surjective

lemma hausdorff : T2Space Space := by infer_instance

instance compact : CompactSpace Space := by
  have h := IsZLattice.isCompact_range_of_periodic lattice proj
    covering.isLocalHomeomorph.continuous (by
      intro z w hw
      have he : proj w = 0 := (QuotientAddGroup.eq_zero_iff w).mpr hw
      rw [map_add,he,add_zero])
  exact ⟨onto.range_eq ▸ h⟩

theorem exists_lift (p : Space) :
    ∃ e : OpenPartialHomeomorph Space V, p ∈ e.source ∧ (e.symm : V → Space) = proj := by
  obtain ⟨v,rfl⟩ := onto p
  obtain ⟨c,hc,he⟩ := (show IsLocalHomeomorph proj from covering.isLocalHomeomorph) v
  exact ⟨c.symm,by rw [he]; exact c.map_source hc,he.symm⟩

def lift (p : Space) := (exists_lift p).choose

lemma center (p : Space) : p ∈ (lift p).source := (exists_lift p).choose_spec.1

lemma inverse (p : Space) : ((lift p).symm : V → Space) = proj :=
  (exists_lift p).choose_spec.2

lemma forward {p z : Space} (hz : z ∈ (lift p).source) : proj (lift p z) = z := by
  rw [← inverse p]
  exact (lift p).left_inv hz

lemma back {p : Space} {v : V} (hv : v ∈ (lift p).target) : lift p (proj v) = v := by
  rw [← inverse p]
  exact (lift p).right_inv hv

lemma translate {p : Space} {v : V} (hv : proj v ∈ (lift p).source) :
    ∃ a : V, (lift p ∘ proj) =ᶠ[𝓝 v] fun w => w + a := by
  let a := lift p (proj v) - v
  have ha : proj a = 0 := by unfold a; rw [map_sub,forward hv,sub_self]
  have ht : v + a ∈ (lift p).target := by
    rw [show v + a = lift p (proj v) by unfold a; abel]
    exact (lift p).map_source hv
  refine ⟨a,?_⟩
  have hs : ContinuousAt (fun w => w + a) v := continuousAt_id.add continuousAt_const
  filter_upwards [hs.eventually ((lift p).open_target.eventually_mem ht)] with w hw
  have h := back (p:=p) (v:=w+a) hw
  rw [map_add,ha,add_zero] at h
  exact h

end Torus

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
