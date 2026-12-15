import JSPPenrose.SchwarzschildInteriorGraph

/-! The stationary slice embeds in the open Schwarzschild region with both original tensors. -/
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

set_option maxHeartbeats 2100000
variable {P : Static M} {m : ℝ}


namespace Static.Isotropic
open SchwarzschildGraph
variable (C : P.Isotropic m) {y : SpatialPoint} {p : M}

namespace Realization
variable {S : Slice P} {C : P.Isotropic m} (F : Realization S C)

def H₀ := F.H ∘ C.chart.chart
def image := SchwarzschildGraph.graph F.H ∘ C.chart.chart
def normal := unitNormal m F.H ∘ C.chart.chart

lemma embedding_chart (C : P.Isotropic m) : Topology.IsOpenEmbedding C.chart.chart :=
  C.chart.chart.isOpenEmbedding C.source

lemma embedded : Topology.IsEmbedding F.image := by
  let f := fun p : M => (⟨C.chart.chart p,C.map_ext p⟩ : exterior m)
  have he : Topology.IsEmbedding (Subtype.val ∘ f) := (embedding_chart C).isEmbedding
  have hi : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp_iff (g := Subtype.val) Topology.IsEmbedding.subtypeVal |>.mp he
  exact F.embedding.comp hi

lemma time_smooth (x : M) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F.H₀ x :=
  (F.smooth _ (C.map_ext x)).contMDiffAt.comp x
    (C.chart.chart_smooth.contMDiffAt (C.chart.chart.open_source.mem_nhds (C.mem x)))

theorem smooth_graph (x : M) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpaceTime) ∞ F.image x := by
  have hg : ContDiffAt ℝ ∞ (SchwarzschildGraph.graph F.H) (C.chart.chart x) :=
    contDiffAt_id.prodMk (F.smooth _ (C.map_ext x))
  exact hg.contMDiffAt.comp x
    (C.chart.chart_smooth.contMDiffAt (C.chart.chart.open_source.mem_nhds (C.mem x)))

lemma diff (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) F.image x v =
      fderiv ℝ (SchwarzschildGraph.graph F.H) (C.chart.chart x) (push C.chart x v) := by
  have hg : ContDiffAt ℝ ∞ (SchwarzschildGraph.graph F.H) (C.chart.chart x) :=
    contDiffAt_id.prodMk (F.smooth _ (C.map_ext x))
  have he := mfderiv_comp x (hg.contMDiffAt.mdifferentiableAt (by simp))
    (C.chart.chart_differentiable.mdifferentiableAt (C.mem x))
  rw [mfderiv_eq_fderiv] at he
  exact DFunLike.congr_fun he v

lemma pulled (x : M) (v w : SpatialTangent x) :
    S.g.metric.inner x v w = SchwarzschildGraph.metric m (C.chart.chart x)
      (mvfderiv (I := 𝓡∂ 3) F.image x v) (mvfderiv (I := 𝓡∂ 3) F.image x w) := by
  rw [F.diff,F.diff,← F.induced _ (C.map_ext x)]
  exact (push_metric C.chart S.g (C.mem x) v w).symm

lemma curvature (x : M) (v w : SpatialTangent x) :
    S.g.secondFundamentalForm x v w =
      -SchwarzschildGraph.metric m (C.chart.chart x) (F.normal x)
        (graphAcceleration m F.H (C.chart.chart x) (push C.chart x v) (push C.chart x w)) := by
  obtain ⟨y,hy,rfl⟩ : ∃ y ∈ C.chart.chart.target, C.chart.chart.symm y = x :=
    ⟨C.chart.chart x,C.chart.chart.map_source (C.mem x),C.chart.chart.left_inv (C.mem x)⟩
  have ht : y ∈ exterior m := by rw [C.target] at hy; exact hy
  have hv (a : SpatialTangent (C.chart.chart.symm y)) :
      C.chart.inverseDifferential y (push C.chart _ a) = a :=
    by
      have he := C.chart.chart_differentiable.symm_comp_deriv (C.chart.chart.map_target hy)
      rw [C.chart.chart.right_inv hy] at he
      exact DFunLike.congr_fun he a
  rw [normal,Function.comp_apply,C.chart.chart.right_inv hy,← F.extrinsic _ ht]
  rw [Slice.curvature,hv,hv]

theorem future (hm : 0 < m) (x : M) : 0 < (F.normal x).2 ∧
    SchwarzschildGraph.metric m (C.chart.chart x) (F.normal x) (F.normal x) = -1 ∧
    ∀ v : SpatialTangent x, SchwarzschildGraph.metric m (C.chart.chart x) (F.normal x)
      (mvfderiv (I := 𝓡∂ 3) F.image x v) = 0 := by
  have ht := C.map_ext x
  obtain ⟨hp,hn,ho⟩ := future_unit_normal hm ht (F.spacelike _ ht)
  refine ⟨hp,hn,fun v => ?_⟩
  rw [F.diff,graph_derivative ((F.smooth _ ht).differentiableAt (by simp))]
  exact ho _

end Realization
end Static.Isotropic
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
