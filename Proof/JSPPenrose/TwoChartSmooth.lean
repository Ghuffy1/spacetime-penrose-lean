import JSPPenrose.TwoChartAtlas

/-! Each map of the original cover is a local diffeomorphism for the induced smooth structure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal



variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

variable {Z : Type*} [TopologicalSpace Z]
local notation "H₃" => EuclideanHalfSpace 3
local notation "I₃" => (𝓡∂ 3)

namespace TwoChartCover
variable (A : TwoChartCover M Z)

theorem forward (s : Bool) :
    letI := A.charts; ContMDiffOn I₃ I₃ ∞ (A.map s) (A.map s).source := by
  let := A.charts
  let := A.manifold
  intro z hz
  let p := A.map s z
  let c := chartAt H₃ p
  have hp : p ∈ c.source := mem_chart_source _ _
  have he : A.block s p ∈ atlas H₃ Z := ⟨s,p,rfl⟩
  have hf : ContMDiffAt I₃ I₃ ∞ (A.block s p) z :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) ⟨hz,hp⟩
  have hi : ContMDiffAt I₃ I₃ ∞ c.symm (A.block s p z) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (c.map_source hp)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hi.comp z hf).congr_of_eventuallyEq
  filter_upwards [(A.map s).continuousAt hz |>.eventually (c.open_source.eventually_mem hp)]
    with y hy
  exact (c.left_inv hy).symm

theorem backward (s : Bool) :
    letI := A.charts; ContMDiffOn I₃ I₃ ∞ (A.map s).symm (A.map s).target := by
  let := A.charts
  let := A.manifold
  intro p hp
  let c := chartAt H₃ p
  have hc : p ∈ c.source := mem_chart_source _ _
  have he : A.block s p ∈ atlas H₃ Z := ⟨s,p,rfl⟩
  have hf : ContMDiffAt I₃ I₃ ∞ c p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hc
  have hx : c p ∈ (A.block s p).target :=
    ⟨c.map_source hc,show c.symm (c p) ∈ (A.map s).target by rw [c.left_inv hc]; exact hp⟩
  have hi : ContMDiffAt I₃ I₃ ∞ (A.block s p).symm (c p) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (hi.comp p hf).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hc] with y hy
  exact congrArg (A.map s).symm (c.left_inv hy).symm

end TwoChartCover

end JSPPenrose.FixedProfileJet.ExhaustionData
