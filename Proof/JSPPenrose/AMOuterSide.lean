import JSPPenrose.AMOuterTests

/-! Orientation of a local containing hypersurface for a regular closed region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


open RegularLevelSurface
variable {f : M → ℝ}

/-- A single local smooth hypersurface containing the frontier suffices.
Its orientation need not be chosen in advance. -/
theorem choose_side (he : closure (interior E) = E) (hp : p ∈ frontier E)
    (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (hz : ∀ᶠ z in 𝓝 p, z ∈ frontier E → f z = 0) :
    (∀ᶠ z in 𝓝 p, z ∈ E ↔ f z ≤ 0) ∨ (∀ᶠ z in 𝓝 p, z ∈ E ↔ 0 ≤ f z) := by
  obtain ⟨L⟩ := exists_level_chart f hf hi hr
  let e := L.chart
  let T := e '' (e.source ∩ interior E)
  have hT : IsOpen T := e.isOpen_image_source_inter isOpen_interior
  have hreg : closure (interior (closure T)) = closure T :=
    Subset.antisymm (isClosed_closure.closure_subset_iff.mpr interior_subset)
      (closure_mono hT.subset_interior_closure)
  have him : e.IsImage E (closure T) := by
    have h : e.IsImage (interior E) T := by
      intro x hx
      constructor
      · rintro ⟨y,⟨hy,hy'⟩,hyx⟩
        exact (e.injOn hy hx hyx) ▸ hy'
      exact fun h => ⟨x,⟨hx,h⟩,rfl⟩
    simpa only [he] using h.closure
  have hcp : p ∈ e.source := L.mem_source
  have htar := e.map_source hcp
  let a := (e p).1
  have hc : e p = (a,0) := Prod.ext rfl ((L.height_eq p hcp).trans (hz.self_of_nhds hp))
  have h₀ : (a,0) ∈ frontier (closure T) := hc ▸ (him.frontier hcp).mpr hp
  have hevent : ∀ᶠ q in 𝓝 (a, (0:ℝ)), q ∈ e.target ∧ (q ∈ frontier (closure T) → q.2 = 0) := by
    rw [← hc]
    have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
      simpa only [e.left_inv hcp] using (e.continuousAt_symm htar).tendsto
    filter_upwards [e.open_target.mem_nhds htar,ht.eventually hz] with q hq hz'
    refine ⟨hq,fun h => ?_⟩
    have h' := (L.height_eq _ (e.map_target hq)).trans
      (hz' ((him.frontier.symm_apply_mem_iff hq).mpr h))
    change (e (e.symm q)).2 = 0 at h'
    rwa [e.right_inv hq] at h'
  obtain ⟨r,hr',hh⟩ := Metric.mem_nhds_iff.mp hevent
  let C := ball a r ×ˢ Ioo (-r) r
  have hball : C ⊆ ball (a,(0:ℝ)) r := by
    intro q hq
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨mem_ball.mp hq.1,hq.2⟩
  have hnear : ∀ᶠ z in 𝓝 p, z ∈ e.source ∧ e z ∈ C := by
    have hC : C ∈ 𝓝 (e p) := by
      rw [hc]
      exact (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self hr',neg_lt_zero.mpr hr',hr'⟩
    exact (e.open_source.eventually_mem hcp).and ((e.continuousAt hcp).preimage_mem_nhds hC)
  rcases region_side_in_product_neighborhood isClosed_closure hreg isOpen_ball
    (convex_ball a r).isPreconnected (mem_ball_self hr') hr' h₀
    (fun q hq => (hh (hball hq)).2) with h|h
  · left
    filter_upwards [hnear] with z hz'
    rw [← L.height_eq z hz'.1]
    exact (him hz'.1).symm.trans (h _ hz'.2)
  right
  filter_upwards [hnear] with z hz'
  rw [← L.height_eq z hz'.1]
  exact (him hz'.1).symm.trans (h _ hz'.2)

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
