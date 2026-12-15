import JSPPenrose.AMOuterChartEquation
import JSPPenrose.AMOuterChartSlope
import JSPPenrose.AMOuterChartRadius
import JSPPenrose.AMOuterGradInterior

/-! Interior curvature and logarithmic angle estimate on every normalized chart. -/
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

open Metric
variable [T2Space M] [SigmaCompactSpace M] {Ω : Set M}

structure Viscous (D : SmoothInitialData M) (Ω : Set M) (N : ℝ) (u : M → ℝ) (ν m : ℝ) : Prop where
  cap : 0 < m
  visc : 0 < ν
  reg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u
  bound : ∀ p ∈ Ω, |m * u p| ≤ N
  eqn : ∀ p ∈ Ω, D.regularizedJang D.secondFundamentalForm m u p + ν * D.laplacian u p = 0

theorem interior_estimate (ho : IsOpen Ω) (hi : Ω ⊆ (𝓡∂ 3).interior M)
    (N : ℝ) (hx : x ∈ c.chart.target) (hxo : c.chart.symm x ∈ Ω)
    (hn : c.metricInCoordinates D x = 1) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      (∀ z ∈ closedBall x (2 * δ), z ∈ c.chart.target ∧ c.chart.symm z ∈ Ω) ∧
      ∀ (u : M → ℝ) (ν m : ℝ), Viscous D Ω N u ν m → ν ≤ m ^ 5 → m ≤ δ →
      ∀ z ∈ ball x δ, origCurv (u ∘ c.chart.symm) z + origGrad (u ∘ c.chart.symm) z ≤ K := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨t,ht,hxt,htΩ⟩ := exists_compact_between isCompact_singleton ho (singleton_subset_iff.mpr hxo)
  obtain ⟨R,hR,hg⟩ := Gradient.interior_gradient D ht ho htΩ (fun _ h => hi h) N
  have hxt' : c.chart.symm x ∈ interior t := singleton_subset_iff.mp hxt
  have hne : ∀ᶠ z in 𝓝 x, z ∈ c.chart.target ∧ c.chart.symm z ∈ t ∧
      ∀ i : SpatialIndex, c.metricInCoordinates D z i i ≤ 2 := by
    filter_upwards [c.chart.open_target.mem_nhds hx,
      (c.chart.continuousAt_symm hx).eventually (isOpen_interior.mem_nhds hxt'),
      diagonal hx hn] with z hz hz' hd
    exact ⟨hz, interior_subset hz', hd⟩
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hne
  obtain ⟨δ,K,hδ,hsmall,hK,hest⟩ := chart_radius (show 0 < min (r/2) 1 by positivity)
    (normalized hx hn) (max N (3 * R))
  have hb (z : SpatialPoint) (hz : z ∈ closedBall x (2 * δ)) : z ∈ c.chart.target ∧
      c.chart.symm z ∈ t ∧ ∀ i : SpatialIndex, c.metricInCoordinates D z i i ≤ 2 :=
    hr' (closedBall_subset_closedBall (by linarith only [le_trans hsmall (min_le_left _ _)]) hz)
  refine ⟨δ,K,hδ,hK,fun z hz => ⟨(hb z hz).1,htΩ (hb z hz).2.1⟩,?_⟩
  intro u ν m h hv hm
  have hl := hg u ν m h.visc.le h.cap (hm.trans (hsmall.trans (min_le_right _ _)))
    h.reg.contMDiffOn h.bound h.eqn
  apply hest _ ν m _ hm
  refine ⟨h.cap,h.visc,hv,?_,?_,?_,?_⟩
  · exact fun z hz => scalar_germ (hb z hz).1 h.reg
  · exact fun z hz => solution (hb z hz).1 h.reg (h.eqn _ (htΩ (hb z hz).2.1))
  · exact fun z hz => (h.bound _ (htΩ (hb z hz).2.1)).trans (le_max_left _ _)
  · intro z hz
    obtain ⟨htg,htz,hdiag⟩ := hb z hz
    exact (coordinate_slope htg hdiag h.reg h.cap.le).trans
      ((mul_le_mul_of_nonneg_left (hl _ htz) (by norm_num : (0:ℝ) ≤ 3)).trans (le_max_right _ _))

end JSPPenrose.AMOuter.Chart
