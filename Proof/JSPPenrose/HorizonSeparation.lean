import JSPPenrose.KruskalProper
import JSPPenrose.HorizonExtension

/-! Interior and boundary injectivity of the extended spacelike graph. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

variable {X : Type*} [TopologicalSpace X] {i : M → X} {x : X}

namespace Extension
variable {A : X → Space} (E : Extension F i A)
include E

theorem product_inside (hm : 0 < m) (z : M) :
    Kruskal.product (A (i z)) = Kruskal.capacity (P.s z) := by
  rw [E.inside,coords_event F hm]
  exact Kruskal.radius_eq _ _ _ _

lemma inside_pos (hm : 0 < m) (z : M) : 0 < Kruskal.product (A (i z)) := by
  rw [E.product_inside hm,Kruskal.capacity]
  exact mul_pos (sq_pos_of_pos (Kruskal.factor_pos (P.bounds z).2)) (P.bounds z).1

lemma outside_zero (h : P.Calibrated m) (L : Atlas S m i) (hx : x ∉ Set.range i) :
    Kruskal.product (A x) = 0 := by
  obtain ⟨D,H⟩ := L.patches x hx
  have hh := (E.edge h H).2.2.1
  rw [Kruskal.product,neg_mul,hh,neg_zero]

theorem separate_interior (hm : 0 < m) {y z : M} (he : A (i y) = A (i z)) : y = z := by
  have hs := (E.product_inside hm y).symm.trans
    ((congrArg Kruskal.product he).trans (E.product_inside hm z))
  have hl := capacity_mono.injOn ⟨(P.bounds y).1.le,(P.bounds y).2⟩
    ⟨(P.bounds z).1.le,(P.bounds z).2⟩ hs
  rw [E.inside,E.inside] at he
  exact C.separate hm (Parameter.level_inj (sq := true) (P.positive y) (P.positive z) hl)
    (congrArg Prod.snd he)

theorem injective [T2Space X] (h : P.Calibrated m) (L : Atlas S m i) :
    Function.Injective A := by
  intro x y he
  by_cases hx : x ∈ Set.range i
  · obtain ⟨p,rfl⟩ := hx
    by_cases hy : y ∈ Set.range i
    · obtain ⟨q,rfl⟩ := hy
      exact congrArg i (E.separate_interior h.mass he)
    exact ((E.inside_pos h.mass p).ne' ((congrArg Kruskal.product he).trans (E.outside_zero h L hy))).elim
  by_cases hy : y ∈ Set.range i
  · obtain ⟨q,rfl⟩ := hy
    exact ((E.inside_pos h.mass q).ne'
      ((congrArg Kruskal.product he.symm).trans (E.outside_zero h L hx))).elim
  obtain ⟨D,H⟩ := L.patches x hx
  obtain ⟨D',H'⟩ := L.patches y hy
  have ht := E.limiting_ray h H
  rw [he] at ht
  exact tendsto_nhds_unique ht (E.limiting_ray h H')

end Extension
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
