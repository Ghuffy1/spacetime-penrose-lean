import JSPPenrose.KruskalOriginalChart

/-! Isotropic coordinates of the open exterior on the original manifold. -/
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

lemma invertible_of_onto {L : SpatialPoint →L[ℝ] SpatialPoint} (h : Function.Surjective L) :
    L.IsInvertible := by
  have hb : Function.Bijective L.toLinearMap :=
    ⟨(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr h,h⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv,rfl⟩

namespace Original
variable (O : Original S d i) (C : P.Isotropic m)

def chart := C.chart.chart ∘ O.r

lemma chart_at (p : M) : O.chart C (i p) = C.chart.chart p := by
  rw [chart,Function.comp_apply,O.inverse p]

lemma chart_reg (p : M) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ (O.chart C) (i p) :=
  (C.chart.chart_smooth.contMDiffAt
    (C.chart.chart.open_source.mem_nhds (C.mem (O.r (i p))))).comp _ (O.r_reg p)

lemma chart_diff (p : M) (v : SpatialTangent p) :
    diff (O.chart C) (i p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i p v) = push C.chart p v := by
  have he := mfderiv_comp_apply p ((O.chart_reg C p).mdifferentiableAt (by simp))
    ((O.smooth p).mdifferentiableAt (by simp)) v
  have hh : (O.chart C ∘ i) = C.chart.chart := funext (O.chart_at C)
  rw [hh] at he
  exact he.symm

lemma coordinate (p : M) : Coordinate (O.chart C) (i p) := by
  refine ⟨O.chart_reg C p,invertible_of_onto ?_⟩
  intro w
  obtain ⟨v,hv⟩ := (C.chart.chartDifferential_isInvertible (C.mem p)).surjective w
  exact ⟨mfderiv (𝓡∂ 3) (𝓡∂ 3) i p v,(O.chart_diff C p v).trans hv⟩

include O in
lemma chart_tangent (K : P.Isotropic m) (p : M) (v : SpatialTangent (i p)) :
    ∃ w : SpatialTangent p, mfderiv (𝓡∂ 3) (𝓡∂ 3) i p w = v := by
  obtain ⟨u,hu⟩ := (K.chart.chartDifferential_isInvertible (K.mem p)).surjective
    (diff (O.chart K) (i p) v)
  exact ⟨u,(O.coordinate K p).invertible.injective ((O.chart_diff K p u).trans hu)⟩

lemma tensors (p : M) (v w : SpatialTangent (i p)) :
    d.metric.inner (i p) v w = S.metric C.chart (C.chart.chart p)
      (diff (O.chart C) (i p) v) (diff (O.chart C) (i p) w) ∧
    d.secondFundamentalForm (i p) v w = S.curvature C.chart (C.chart.chart p)
      (diff (O.chart C) (i p) v) (diff (O.chart C) (i p) w) := by
  obtain ⟨a,rfl⟩ := O.chart_tangent C p v
  obtain ⟨b,rfl⟩ := O.chart_tangent C p w
  rw [← O.first,← O.second,O.chart_diff,O.chart_diff,Slice.metric,
    push_metric C.chart S.g (C.mem p),push_second C.chart S (C.mem p)]
  exact ⟨rfl,rfl⟩

end Original
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
