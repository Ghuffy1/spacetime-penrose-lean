import JSPPenrose.SeamTransverse
import JSPPenrose.LiftedSeam

/-! The transverse coordinate is a regular defining function in a three-dimensional smooth chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}


theorem seam_equation {c : SmoothCoordinateChart M}
    (hf : ContMDiffOn (𝓡∂ 3) 𝓟₃ ∞ e e.source)
    (hb : ContMDiffOn 𝓟₃ (𝓡∂ 3) ∞ e.symm e.target)
    (hp : p ∈ e.source) (he : (e p).1 = -1) (hc : p ∈ c.chart.source) :
    let φ := fun y => -1 - (e (c.chart.symm y)).1
    ContDiffAt ℝ 2 φ (c.chart p) ∧ grad φ (c.chart p) ≠ 0 ∧ φ (c.chart p) = 0 := by
  let φ := fun y => -1 - (e (c.chart.symm y)).1
  have hcp := c.chart.left_inv hc
  have he' : c.chart.symm (c.chart p) ∈ e.source := hcp.symm ▸ hp
  have hv := c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds (c.chart.map_source hc))
  have hφ : ContDiffAt ℝ 2 φ (c.chart p) :=
    contDiffAt_const.sub ((((hf.contMDiffAt (e.open_source.mem_nhds he')).comp _ hv).fst).contDiffAt.of_le
      (by simp))
  refine ⟨hφ,?_,by simp only [hcp,he,sub_self]⟩
  let f := fun t : ℝ => (t,(e p).2)
  have hft : f (-1) = e p := Prod.ext he.symm rfl
  have ht : f (-1) ∈ e.target := hft.symm ▸ e.map_source hp
  have hfp : e.symm (f (-1)) = p := hft ▸ e.left_inv hp
  have hcs : e.symm (f (-1)) ∈ c.chart.source := hfp.symm ▸ hc
  have hs : ContMDiffAt 𝓘(ℝ,ℝ) 𝓟₃ ∞ f (-1) := contMDiffAt_id.prodMk contMDiffAt_const
  have hg := (hb.contMDiffAt (e.open_target.mem_nhds ht)).comp _ hs
  have hj := (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hcs)).comp (-1:ℝ) hg
  apply seam_transverse (hφ.differentiableAt (by norm_num))
    (hj.contDiffAt.differentiableAt (by simp)) (congrArg c.chart hfp)
  filter_upwards [hs.continuousAt.eventually (e.open_target.eventually_mem ht),
    hg.continuousAt.eventually (c.chart.open_source.eventually_mem hcs)] with t ht' ht''
  change -1 - (e (c.chart.symm (c.chart (e.symm (f t))))).1 = -1-t
  rw [c.chart.left_inv (show e.symm (f t) ∈ c.chart.source from ht''),e.right_inv ht']

end JSPPenrose.FixedProfileJet.ExhaustionData
