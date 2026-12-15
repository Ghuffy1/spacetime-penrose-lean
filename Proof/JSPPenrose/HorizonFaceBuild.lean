import JSPPenrose.HorizonFaceDomain

/-! Building a smooth horizon patch from the actual one-sided inclusion and physical fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Patch.Chart

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "U" => Set.range (𝓡∂ 3)
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {o : X} {z : E}
local notation "C" => extChartAt (𝓡∂ 3) o
open BoundaryPoint


open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 155000

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {P : Static M} {S : Slice P} {i : M → X}
  (O : Restriction S R i)


variable (B : Fields R o) (ho : o ∈ (𝓡∂ 3).boundary X) (h : Fills i o)


include O h in
lemma axes_inside :
    ∀ᶠ z in 𝓝 (C o), 0 < A.t z →
      ContMDiffAt 𝓘(ℝ,E) (𝓡∂ 3) ∞ (inverse O o) z ∧
      i (inverse O o z) = (C).symm z ∧
      Coordinate C (i (inverse O o z)) ∧
      ∀ v, mfderiv (𝓡∂ 3) (𝓡∂ 3) i (inverse O o z)
        (mfderiv 𝓘(ℝ,E) (𝓡∂ 3) (inverse O o) z v) = axes C v (i (inverse O o z)) := by
  filter_upwards [eventually_eventually_nhds.mpr (inverse_on O h)] with z hz
  intro hp
  obtain ⟨ht,he,hs,_⟩ := hz.self_of_nhds hp
  have hc : Coordinate C (i (inverse O o z)) := by rw [he]; exact coord ((C).map_target ht)
  refine ⟨hs,he,hc,diff_axes O hs hc ?_⟩
  filter_upwards [hz,A.t.continuous.continuousAt.eventually_const_lt hp] with y hy h'
  exact (hy h').2.2.2

def build (O : Restriction S R i) (B : Fields R o) (ho : o ∈ (𝓡∂ 3).boundary X)
    (h : Fills i o) : Patch S where
  A := A
  p := C o
  face := center ho
  j := inverse O o
  G := B.G
  u := B.u
  X := B.Y
  g_reg := Eventually.of_forall fun _ => B.g_reg.contDiffAt
  u_reg := Eventually.of_forall fun _ => B.u_reg.contDiffAt
  X_reg := Eventually.of_forall fun _ => B.y_reg.contDiffAt
  inv := by
    have he := B.g_eq.self_of_nhdsWithin (show C o ∈ U from ⟨_,rfl⟩)
    rw [he,Function.comp_apply,(C).left_inv (mem_extChartAt_source o)]
    exact gram_inv d (valid o).self_of_nhds
  chart := by
    filter_upwards [axes_inside O h,eventually_nhdsWithin_iff.mp B.g_eq,
      eventually_nhdsWithin_iff.mp B.u_eq,eventually_nhdsWithin_iff.mp B.y_eq]
      with z hz hg hu hy
    intro hp
    have hm := mem_of_mem_nhds (inside_mem hp)
    obtain ⟨hs,he,hc,hd⟩ := hz hp
    refine ⟨hs,?_,?_,?_,?_⟩
    · intro w
      refine ⟨diff C _ (mfderiv (𝓡∂ 3) (𝓡∂ 3) i (inverse O o z) w),?_⟩
      apply (O.local_metric.invertible _).injective
      rw [hd,hc.axes_left]
    · rw [O.lapse,he]
      exact hu hm
    · apply (O.local_metric.invertible _).injective
      have hv : B.Y z = diff C (i (inverse O o z)) (R.Y (i (inverse O o z))) := by
        rw [he]
        exact hy hm
      rw [O.shift,hd,hv,hc.axes_left]
    · intro v w
      rw [O.first,hd,hd,he,hg hm,Function.comp_apply,gram_apply]

end Robinson.Patch.Chart
end JSPPenrose.FixedProfileJet.ExhaustionData
