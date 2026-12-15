import JSPPenrose.HorizonFaceFields

/-! Inverting the inclusion on a one-sided coordinate neighborhood. -/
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


def Fills (i : M → X) (o : X) : Prop :=
  ∀ᶠ y in 𝓝 o, 0 < A.t (extChartAt (𝓡∂ 3) o y) → y ∈ Set.range i

def inverse (O : Restriction S R i) (o : X) : E → M :=
  O.r ∘ (extChartAt (𝓡∂ 3) o).symm

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma inside_mem {z : E} (hz : 0 < A.t z) : U ∈ 𝓝 z := by
  rw [← half]
  filter_upwards [A.t.continuous.continuousAt.eventually_const_lt hz] with y hy
  exact hy.le

include O

lemma inv_eq (hy : x ∈ Set.range i) : i (O.r x) = x := by
  obtain ⟨w,rfl⟩ := hy
  rw [O.inverse w]

lemma reg_at (hy : x ∈ Set.range i) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ O.r x := by
  obtain ⟨w,rfl⟩ := hy
  exact O.r_reg w

lemma inverse_on (h : Fills i o) :
    ∀ᶠ z in 𝓝 (C o), 0 < A.t z → z ∈ (C).target ∧
      i (inverse O o z) = (C).symm z ∧
      ContMDiffAt 𝓘(ℝ,E) (𝓡∂ 3) ∞ (inverse O o) z ∧
      C (i (inverse O o z)) = z := by
  have ht := eventually_nhdsWithin_iff.mp ((out o).eventually h)
  have hs := eventually_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) o)
  filter_upwards [ht,hs] with z hz hy
  intro hp
  have hm := mem_of_mem_nhds (inside_mem hp)
  have hh := hy hm
  have hi := hz hm (by rwa [(C).right_inv hh])
  have he : i (inverse O o z) = (C).symm z := inv_eq O hi
  refine ⟨hh,he,(reg_at O hi).comp z ?_,?_⟩
  · exact (contMDiffWithinAt_extChartAt_symm_range o hh).contMDiffAt (inside_mem hp)
  rw [he,(C).right_inv hh]

lemma diff_axes (hz : ContMDiffAt 𝓘(ℝ,E) (𝓡∂ 3) ∞ (inverse O o) z)
    (hc : Coordinate C (i (inverse O o z))) (he : (C ∘ i ∘ inverse O o) =ᶠ[𝓝 z] id) (v : E) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) i (inverse O o z)
      (mfderiv 𝓘(ℝ,E) (𝓡∂ 3) (inverse O o) z v) = axes C v (i (inverse O o z)) := by
  have hi := (O.smooth (inverse O o z)).mdifferentiableAt (by simp)
  have hj := hz.mdifferentiableAt (by simp)
  have ha := mfderiv_comp_apply z (hc.reg.mdifferentiableAt (by simp)) (hi.comp z hj) v
  rw [mfderiv_eq_fderiv (f := C ∘ i ∘ inverse O o),he.fderiv_eq,fderiv_id] at ha
  apply hc.invertible.injective
  rw [hc.axes_right]
  rw [mfderiv_comp_apply z hi hj] at ha
  exact ha.symm

end Robinson.Patch.Chart
end JSPPenrose.FixedProfileJet.ExhaustionData
