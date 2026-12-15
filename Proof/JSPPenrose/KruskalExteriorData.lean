import JSPPenrose.KruskalInteriorChart
import JSPPenrose.KruskalHorizonData

/-! The original interior, in the isotropic chart on the same graph as the null-coordinate embedding. -/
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

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {A : X → Space}

def graphPoint (m : ℝ) (H : SpatialPoint → ℝ) (y : SpatialPoint) : Space :=
  (kruskal m (radiusOfNorm m (lapseSq m y)) (H y), ‖y‖⁻¹ • y)

def AtExterior (d : SmoothInitialData X) (m : ℝ) (A : X → Space) (x : X) :=
  ∃ (c : X → SpatialPoint) (H : SpatialPoint → ℝ), Coordinate c x ∧
    c x ∈ exterior m ∧ ContDiffAt ℝ ∞ H (c x) ∧ 0 < SchwarzschildGraph.cone m H (c x) ∧
    A =ᶠ[𝓝 x] graphPoint m H ∘ c ∧
    ∀ v w : SpatialTangent x,
      d.metric.inner x v w =
        SchwarzschildGraph.metric m (c x)
          (fderiv ℝ (SchwarzschildGraph.graph H) (c x) (diff c x v))
          (fderiv ℝ (SchwarzschildGraph.graph H) (c x) (diff c x w)) ∧
      d.secondFundamentalForm x v w =
        -SchwarzschildGraph.metric m (c x) (unitNormal m H (c x))
          (graphAcceleration m H (c x) (diff c x v) (diff c x w))

lemma coords_graph (F : Static.Isotropic.Realization S C) (p : M) :
    coords F p = graphPoint m F.H (C.chart.chart p) := by
  have hn := C.norm_eq (C.map_ext p)
  rw [C.chart.chart.left_inv (C.mem p)] at hn
  rw [coords,graphPoint,nullPair,← hn,C.radial]
  rfl

namespace Original
variable (O : Original S d i)

include O in
theorem exterior_data (E : Extension F i A) (p : M) : AtExterior d m A (i p) := by
  have he : A =ᶠ[𝓝 (i p)] graphPoint m F.H ∘ O.chart C := by
    filter_upwards [O.openMap.isOpen_range.mem_nhds (Set.mem_range_self p)] with y hy
    obtain ⟨q,rfl⟩ := hy
    rw [E.inside,Function.comp_apply,O.chart_at,coords_graph]
  refine ⟨O.chart C,F.H,O.coordinate C p,?_,?_,?_,he,?_⟩
  · rw [O.chart_at]; exact C.map_ext p
  · rw [O.chart_at]; exact F.smooth _ (C.map_ext _)
  · rw [O.chart_at]; exact F.spacelike _ (C.map_ext _)
  intro v w
  obtain ⟨h₁,h₂⟩ := O.tensors C p v w
  rw [O.chart_at]
  exact ⟨h₁.trans (F.induced _ (C.map_ext p) _ _),h₂.trans (F.extrinsic _ (C.map_ext p) _ _)⟩

end Original
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
