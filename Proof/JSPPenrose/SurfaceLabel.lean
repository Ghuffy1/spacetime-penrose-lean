import JSPPenrose.SheetStripTransfer

/-! Open smooth identifications for the labels of a product strip. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {S Y X : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    [TopologicalSpace Y] [ChartedSpace SurfacePoint Y]
    [TopologicalSpace X] [ChartedSpace SurfacePoint X]

structure SurfaceLabel (S X : Type*) [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    [TopologicalSpace X] [ChartedSpace SurfacePoint X] where
  j : OpenPartialHomeomorph S X
  source : j.source = univ
  forward : ContMDiff (𝓡 2) (𝓡 2) ∞ j
  backward : ContMDiffOn (𝓡 2) (𝓡 2) ∞ j.symm j.target

namespace SurfaceLabel
variable (a : SurfaceLabel S X) (Y)

theorem range (z : S) : a.j z ∈ a.j.target :=
  a.j.map_source (a.source.symm ▸ mem_univ z)

theorem inv (z : S) : a.j.symm (a.j z) = z :=
  a.j.left_inv (a.source.symm ▸ mem_univ z)

open Topology in
def inl [Nonempty S] : SurfaceLabel S (S ⊕ Y) := by
  let f := @Sum.inl S Y
  let e := IsOpenEmbedding.inl.toOpenPartialHomeomorph f
  refine ⟨e,rfl,ContMDiff.inl,?_⟩
  obtain ⟨z⟩ := ‹Nonempty S›
  have h : ContMDiff (𝓡 2) (𝓡 2) ∞ (Sum.elim id (fun _ : Y => z)) :=
    contMDiff_id.sumElim contMDiff_const
  apply h.contMDiffOn.congr
  intro x hx
  have hi : f (e.symm x) = x := e.right_inv hx
  exact (congrArg (Sum.elim id (fun _ : Y => z)) hi)

open Topology in
def inr (S : Type*) [TopologicalSpace S] [ChartedSpace SurfacePoint S] [Nonempty Y] :
    SurfaceLabel Y (S ⊕ Y) := by
  let f := @Sum.inr S Y
  let e := IsOpenEmbedding.inr.toOpenPartialHomeomorph f
  refine ⟨e,rfl,ContMDiff.inr,?_⟩
  obtain ⟨z⟩ := ‹Nonempty Y›
  have h : ContMDiff (𝓡 2) (𝓡 2) ∞ (Sum.elim (fun _ : S => z) id) :=
    contMDiff_const.sumElim contMDiff_id
  apply h.contMDiffOn.congr
  intro x hx
  have hi : f (e.symm x) = x := e.right_inv hx
  exact (congrArg (Sum.elim (fun _ : S => z) id) hi)

end SurfaceLabel

end JSPPenrose.FixedProfileJet.ExhaustionData
