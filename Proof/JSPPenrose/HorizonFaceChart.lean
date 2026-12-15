import JSPPenrose.BorelExtension
import JSPPenrose.OrbitConstruction

/-! The standard half-space chart and its smooth extensions at a physical boundary point. -/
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


def A : Face E where
  t := EuclideanSpace.proj (𝕜 := ℝ) 0
  e := EuclideanSpace.single 0 1
  unit := by simp

lemma half : Face.Jets.half A = U := by
  ext v
  constructor
  · exact fun hv => ⟨⟨v,hv⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact y.property

lemma t (z : E) : A.t z = z 0 := rfl

lemma coord (hx : x ∈ (C).source) : Coordinate C x :=
  ⟨contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := 𝓡∂ 3)]),
    isInvertible_mfderiv_extChartAt hx⟩

lemma valid (o : X) : ∀ᶠ x in 𝓝 o, Coordinate (extChartAt (𝓡∂ 3) o) x :=
  by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 3) o] with y hy
    exact coord hy

lemma edge (hx : x ∈ (C).source) :
    x ∈ (𝓡∂ 3).boundary X ↔ A.t (C x) = 0 :=
  boundary_iff_chart_zero o x (by rwa [← extChartAt_source (I := 𝓡∂ 3)])

lemma center (ho : o ∈ (𝓡∂ 3).boundary X) : A.t (C o) = 0 :=
  (edge (mem_extChartAt_source o)).mp ho

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma into (o : X) : Tendsto (extChartAt (𝓡∂ 3) o) (𝓝 o)
    (𝓝[U] (extChartAt (𝓡∂ 3) o o)) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt o,
    Eventually.of_forall fun y => ⟨(chartAt (EuclideanHalfSpace 3) o) y,rfl⟩⟩

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma out (o : X) : Tendsto (extChartAt (𝓡∂ 3) o).symm
    (𝓝[U] (extChartAt (𝓡∂ 3) o o)) (𝓝 o) := by
  let c := extChartAt (𝓡∂ 3) o
  have h : Tendsto c.symm (𝓝 (c o)) (𝓝 (c.symm (c o))) := continuousAt_extChartAt_symm o
  rw [c.left_inv (mem_extChartAt_source o)] at h
  exact h.mono_left nhdsWithin_le_nhds

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem extend_local {u : X → F}
    (h : ∀ᶠ y in 𝓝 o, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,F) ∞ u y) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝[U] (C o)] (u ∘ (C).symm) := by
  rw [← half]
  apply Face.Jets.extend_smooth
  rw [half]
  filter_upwards [(out o).eventually h,extChartAt_target_mem_nhdsWithin
    (I := 𝓡∂ 3) o] with y hy hs
  rw [← contMDiffWithinAt_iff_contDiffWithinAt]
  exact hy.comp_contMDiffWithinAt _ (contMDiffWithinAt_extChartAt_symm_range o hs)

end Robinson.Patch.Chart
end JSPPenrose.FixedProfileJet.ExhaustionData
