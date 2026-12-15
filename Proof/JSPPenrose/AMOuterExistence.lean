import JSPPenrose.AMOuterChartInterior
import JSPPenrose.InteriorViscousSolutions

/-! Global smooth representatives for viscous capillary approximations near a compact interior set. -/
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

open Metric SmoothInitialData
variable [T2Space M] [SigmaCompactSpace M] {s : Set M}

theorem compact_solutions (D : SmoothInitialData M) (e : AsymptoticEnd M)
    (hs : IsCompact s) (hi : s ⊆ (𝓡∂ 3).interior M) :
    ∃ N ≥ (0 : ℝ), ∀ ν m : ℝ, 0 < ν → 0 < m → ∃ u, Viscous D s N u ν m := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have ho : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  obtain ⟨t,ht,hst,hti⟩ := exists_compact_between hs ho hi
  obtain ⟨N,hN,H⟩ := ManifoldMixedGraph.IntrinsicH1.interior_viscous_solutions D e
    (isOpen_interior (s:=t)) (ht.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset ht.isClosed)) (interior_subset.trans hti)
  refine ⟨N,hN,?_⟩
  intro ν m hν hm
  obtain ⟨v,hv,hb,he⟩ := H ν m hν hm
  obtain ⟨u,hu,_,U,hU,hsU,_,huv⟩ :=
    exists_compact_smooth_scalar_localization s (interior t) hs isOpen_interior hst v hv
  refine ⟨u,hm,hν,hu,?_,?_⟩
  · intro p hp
    rw [huv (hsU hp), abs_mul, abs_of_pos hm, mul_comm]
    exact (le_div_iff₀ hm).mp (hb p (hst hp))
  · intro p hp
    have hh : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 v p :=
      ((hv p (hst hp)).contMDiffAt (isOpen_interior.mem_nhds (hst hp))).of_le (by simp)
    have h : u =ᶠ[𝓝 p] v := by
      filter_upwards [hU.mem_nhds (hsU hp)] with z hz using huv hz
    simpa only [regularizedJang, jangTensorTrace, jangMeanCurvature, jangWeight,
      D.gradient_eq_of_eventuallyEq h, D.hessianTensor_eq_of_eventuallyEq h hh,
      D.laplacian_eq_of_eventuallyEq h hh, h.self_of_nhds] using he p (hst hp)

theorem local_control (D : SmoothInitialData M) (N : ℝ)
    (hi : s ⊆ (𝓡∂ 3).interior M) (hp : p ∈ interior s) :
    ∃ (a : SmoothCoordinateChart M) (z : SpatialPoint) (δ K : ℝ),
      a.chart.symm z = p ∧ a.metricInCoordinates D z = 1 ∧
      0 < δ ∧ 0 < K ∧
      (∀ y ∈ closedBall z (2 * δ), y ∈ a.chart.target ∧ a.chart.symm y ∈ interior s) ∧
      ∀ (u : M → ℝ) (ν m : ℝ), Viscous D s N u ν m → ν ≤ m ^ 5 → m ≤ δ →
      ∀ y ∈ ball z δ, origCurv (u ∘ a.chart.symm) y + origGrad (u ∘ a.chart.symm) y ≤ K := by
  obtain ⟨a,z,hz,he,hn⟩ := chart_at_point D (p:=p) (hi (interior_subset hp))
  obtain ⟨δ,K,hδ,hK,ho,hest⟩ := interior_estimate isOpen_interior (interior_subset.trans hi)
    N hz (he.symm ▸ hp) hn
  refine ⟨a,z,δ,K,he,hn,hδ,hK,ho,?_⟩
  intro u ν m h hv hm
  exact hest u ν m ⟨h.cap,h.visc,h.reg,fun x hx => h.bound x (interior_subset hx),
    fun x hx => h.eqn x (interior_subset hx)⟩ hv hm

end JSPPenrose.AMOuter.Chart
