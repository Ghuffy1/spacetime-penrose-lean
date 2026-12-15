import JSPPenrose.AMOuterChartNormalize
import JSPPenrose.AMOuterCurvature

/-! Smooth chart coefficients for the graph equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M} {x : SpatialPoint}
open Curvature

def background (c : SmoothCoordinateChart M) (D : SmoothInitialData M) : Background where
  inv i j z := (c.metricInCoordinates D z)⁻¹ i j
  conn i j k z := coordinateChristoffel (c.metricInCoordinates D) z i j k
  K i j z := c.tensorInCoordinates D z i j

theorem inv_sym (D : SmoothInitialData M) (hx : x ∈ c.chart.target) :
    Sym (invAt (background c D) x) := by
  intro i j
  have h := (c.metricInCoordinates_posDef D hx).inv.isHermitian.apply j i
  simpa only [star_trivial, invAt, background] using h

theorem inv_germ (D : SmoothInitialData M) (hx : x ∈ c.chart.target) (i j : SpatialIndex) :
    Germ ((background c D).inv i j) x := by
  filter_upwards [c.chart.open_target.mem_nhds hx] with z hz
  have h := contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt D hz)
    (c.metricInCoordinates_posDef D hz).det_pos.ne'
  exact (tensorEntryMap i j).contDiff.contDiffAt.comp z h

theorem conn_germ (D : SmoothInitialData M) (hx : x ∈ c.chart.target) (i j k : SpatialIndex) :
    Germ ((background c D).conn i j k) x := by
  filter_upwards [c.chart.open_target.mem_nhds hx] with z hz
  have hpartial (a b d : SpatialIndex) : ContDiffAt ℝ ∞
      (partialDerivative a (fun y => c.metricInCoordinates D y b d)) z :=
    ((c.metricEntry_contDiffAt D b d hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (ContDiffAt.sum fun l _ =>
    ((inv_germ D hz i l).smooth).mul
      (((hpartial j l k).add (hpartial k j l)).sub (hpartial l j k))).div_const 2

theorem tensor_germ (D : SmoothInitialData M) (hx : x ∈ c.chart.target) (i j : SpatialIndex) :
    Germ ((background c D).K i j) x := by
  filter_upwards [c.chart.open_target.mem_nhds hx] with z hz using c.tensorEntry_contDiffAt D i j hz

theorem normalized (hx : x ∈ c.chart.target) (hm : c.metricInCoordinates D x = 1) :
    Normalized (background c D) x := by
  refine ⟨inv_germ D hx, ?_, conn_germ D hx, tensor_germ D hx⟩
  intro i j
  simp only [background, hm, inv_one, Matrix.one_apply, eye]

theorem scalar_germ (hx : x ∈ c.chart.target) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) :
    Germ (u ∘ c.chart.symm) x := by
  filter_upwards [c.chart.open_target.mem_nhds hx] with z hz using c.scalar_contDiffAt u hu hz

end JSPPenrose.AMOuter.Chart
