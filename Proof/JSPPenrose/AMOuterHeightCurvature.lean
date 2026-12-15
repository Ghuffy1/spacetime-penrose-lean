import JSPPenrose.AMOuterHeightStrip
import JSPPenrose.AMOuterCylinderRadius

/-! Uniform curvature and logarithmic vertical-angle control on the middle strip. -/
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

open Metric SmoothInitialData JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter
variable {T : Set M}

theorem strip_estimate (hT : IsCompact T) (hx : x ∈ c.chart.target)
    (hxo : c.chart.symm x ∈ interior T) (hn : c.metricInCoordinates D x = 1) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      (∀ z ∈ closedBall x (2 * δ), z ∈ c.chart.target ∧ c.chart.symm z ∈ interior T) ∧
      ∀ (u : M → ℝ) (ν m a : ℝ), Unforced D T u ν m a → m ≤ δ →
      ∀ z ∈ ball x δ, |u (c.chart.symm z) - a| ≤ 1 →
        origCurv (u ∘ c.chart.symm) z + origGrad (u ∘ c.chart.symm) z ≤ K := by
  obtain ⟨R,hR,hg⟩ := Gradient.height_strip D hT
  have hne : ∀ᶠ z in 𝓝 x, z ∈ c.chart.target ∧ c.chart.symm z ∈ interior T ∧
      ∀ i : SpatialIndex, c.metricInCoordinates D z i i ≤ 2 := by
    filter_upwards [c.chart.open_target.mem_nhds hx,
      (c.chart.continuousAt_symm hx).eventually (isOpen_interior.mem_nhds hxo),
      diagonal hx hn] with z hz hz' hd
    exact ⟨hz,hz',hd⟩
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hne
  obtain ⟨δ,K,hδ,hsmall,hK,hest⟩ := cylinder_radius (show 0 < min (r/2) (1/2) by positivity)
    (min_le_right _ _) (normalized hx hn) (max 1 (3 * R))
  have hb (z : SpatialPoint) (hz : z ∈ closedBall x (2 * δ)) : z ∈ c.chart.target ∧
      c.chart.symm z ∈ interior T ∧ ∀ i : SpatialIndex, c.metricInCoordinates D z i i ≤ 2 :=
    hr' (closedBall_subset_closedBall (by linarith only [le_trans hsmall (min_le_left _ _)]) hz)
  refine ⟨δ,K,hδ,hK,fun z hz => ⟨(hb z hz).1,(hb z hz).2.1⟩,?_⟩
  intro u ν m a h hm
  have hl := hg u ν m a h (by linarith [hsmall.trans (min_le_right _ _)])
  apply hest (u ∘ c.chart.symm) ν m a _ hm
  refine ⟨h.mass,h.visc,h.visc5,?_,?_,?_,?_⟩
  · exact fun z hz => scalar_germ (hb z hz).1 h.smooth
  · exact fun z hz ha => solution (hb z hz).1 h.smooth
      (h.equation _ (interior_subset (hb z hz).2.1) (ha.trans (by norm_num)))
  · exact fun z hz ha => (h.height _ (interior_subset (hb z hz).2.1)
      (ha.trans (by norm_num))).trans (le_max_left _ _)
  · intro z hz ha
    obtain ⟨htg,htz,hdiag⟩ := hb z hz
    exact (coordinate_slope htg hdiag h.smooth h.mass.le).trans
      ((mul_le_mul_of_nonneg_left (hl _ (interior_subset htz) ha)
        (by norm_num : (0:ℝ) ≤ 3)).trans (le_max_right _ _))

theorem local_strip_control (D : SmoothInitialData M) (hT : IsCompact T)
    (hi : T ⊆ (𝓡∂ 3).interior M) (hp : p ∈ interior T) :
    ∃ (c : SmoothCoordinateChart M) (x : SpatialPoint) (δ K : ℝ),
      c.chart.symm x = p ∧ c.metricInCoordinates D x = 1 ∧ 0 < δ ∧ 0 < K ∧
      (∀ z ∈ closedBall x (2 * δ), z ∈ c.chart.target ∧ c.chart.symm z ∈ interior T) ∧
      ∀ (u : M → ℝ) (ν m a : ℝ), Unforced D T u ν m a → m ≤ δ →
      ∀ z ∈ ball x δ, |u (c.chart.symm z) - a| ≤ 1 →
        origCurv (u ∘ c.chart.symm) z + origGrad (u ∘ c.chart.symm) z ≤ K := by
  obtain ⟨c,x,hx,he,hn⟩ := chart_at_point D (p:=p) (hi (interior_subset hp))
  obtain ⟨δ,K,hδ,hK,ho,hest⟩ := strip_estimate hT hx (he.symm ▸ hp) hn
  exact ⟨c,x,δ,K,he,hn,hδ,hK,ho,hest⟩

end JSPPenrose.AMOuter.Chart
