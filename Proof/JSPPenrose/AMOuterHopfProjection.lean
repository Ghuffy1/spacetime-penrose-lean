import JSPPenrose.AMOuterHopfSupport
import JSPPenrose.RestBoundaryNeighborhood

/-! Local retraction of the half-space chart to its face and the intrinsic Lipschitz estimate on product charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Hopf
open BoundaryModel

def retract (z : BoundaryPoint M) (y : M) : M :=
  (chartAt (EuclideanHalfSpace 3) z.val).symm
    (halfSpaceInclusion (projection (extChartAt (𝓡∂ 3) z.val y)))

theorem dist_project (x : SpatialPoint) (hx : 0 ≤ x 0) :
    dist x (inclusion (projection x)) = x 0 := by
  have he : x - inclusion (projection x) = x 0 • spatialDirection 0 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [inclusion_zero,spatialDirection]
    simp [inclusion_succ,projection_apply,spatialDirection,Fin.succ_ne_zero]
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx]
  simp [spatialDirection]

theorem retract_properties (z : BoundaryPoint M) :
    Tendsto (retract z) (𝓝 z.val) (𝓝 z.val) ∧ ∀ᶠ y in 𝓝 z.val,
      retract z y ∈ (𝓡∂ 3).boundary M ∧
      dist (extChartAt (𝓡∂ 3) z.val y) (extChartAt (𝓡∂ 3) z.val (retract z y)) =
        BoundaryPoint.height z y := by
  let c := chartAt (EuclideanHalfSpace 3) z.val
  let R := fun y => halfSpaceInclusion (projection (c y).val)
  have hz : z.val ∈ c.source := mem_chart_source _ _
  have he : R z.val = c z.val :=
    Subtype.ext (inclusion_projection ((boundary_iff_chart_zero _ _ hz).mp z.2))
  have hc : ContinuousAt R z.val := halfSpaceInclusion_continuous.continuousAt.comp
    (projection.continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp
      (c.continuousAt hz)))
  have ht : Tendsto R (𝓝 z.val) (𝓝 (c z.val)) := by rw [← he]; exact hc
  have ht' := c.map_source hz
  constructor
  · have hk := (c.continuousAt_symm ht').tendsto.comp ht
    rw [c.left_inv hz] at hk
    exact hk
  filter_upwards [ht.eventually (c.open_target.mem_nhds ht')] with y hy
  refine ⟨BoundaryPoint.chartInversePoint_mem z hy,?_⟩
  change dist (c y).val (c (c.symm (R y))).val = _
  rw [c.right_inv hy]
  exact dist_project (c y).val (c y).property

theorem chart_lip {w : ℝ × M → ℝ}
    (hw : ContMDiffAt (𝓘(ℝ,ℝ).prod (𝓡∂ 3)) 𝓘(ℝ,ℝ) ∞ w (0,p)) :
    ∃ C > (0:ℝ), ∃ U ∈ 𝓝 ((0:ℝ),p), ∀ x ∈ U, ∀ y ∈ U,
      |w x - w y| ≤ C * max (dist x.1 y.1)
        (dist (extChartAt (𝓡∂ 3) p x.2) (extChartAt (𝓡∂ 3) p y.2)) := by
  let I := 𝓘(ℝ,ℝ).prod (𝓡∂ 3)
  let c := extChartAt I ((0:ℝ),p)
  have ht : ContDiffWithinAt ℝ 1 (w ∘ c.symm) (Set.range I) (c (0,p)) :=
    (contMDiffAt_iff_source.mp (hw.of_le (m:=1) (by simp))).contDiffWithinAt
  obtain ⟨C,V,hV,hl⟩ := ht.exists_lipschitzOnWith I.convex_range
  have hm : c ⁻¹' V ∈ 𝓝 ((0:ℝ),p) := by
    change V ∈ map c (𝓝 ((0:ℝ),p))
    rw [show map c (𝓝 ((0:ℝ),p)) = 𝓝[Set.range I] (c (0,p)) from map_extChartAt_nhds _]
    exact hV
  refine ⟨C+1,by positivity,c.source ∩ c ⁻¹' V,inter_mem (extChartAt_source_mem_nhds _) hm,?_⟩
  intro x hx y hy
  have he := hl.dist_le_mul _ hx.2 _ hy.2
  simp only [Function.comp_apply,c.left_inv hx.1,c.left_inv hy.1,Real.dist_eq] at he
  have hd : dist (c x) (c y) = max (dist x.1 y.1)
      (dist (extChartAt (𝓡∂ 3) p x.2) (extChartAt (𝓡∂ 3) p y.2)) := by
    dsimp only [c,I]
    rw [extChartAt_prod]
    rfl
  rw [← hd]
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end Hopf

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
