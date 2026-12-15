module
public import JSPPenrose.CoupledRepresentatives
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter Metric Set Manifold SmoothCoordinateChart
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- A closed truncation includes the flat face whenever it contains the entire
positive part of an open coordinate patch. -/
theorem closed_half_patch_maps_to_truncation (c : SmoothCoordinateChart M) {U : Set SpatialPoint} {D : Set M}
    (hU : IsOpen U) (ht : U ⊆ c.chart.target) (hD : IsClosed D)
    (hpos : MapsTo c.chart.symm (U ∩ CompactFlatHessian.spatialPositiveSide 0) D) :
    MapsTo c.chart.symm (FlatSeeley.upper ∩ U) D := by
  rintro x ⟨hx,hxU⟩
  by_contra h
  have hcl := (c.chart.continuousAt_symm (ht hxU)).preimage_mem_nhds (hD.isOpen_compl.mem_nhds h)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hxU) hcl)
  let y := x + (ε/2) • spatialDirection (0:SpatialIndex)
  have hyn : dist y x < ε := by
    simpa [y,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hε),abs_of_pos hε,spatialDirection] using half_lt_self hε
  have hy : y∈U ∩ (c.chart.symm ⁻¹' Dᶜ) := hball (Metric.mem_ball.mpr hyn)
  have hp : y∈CompactFlatHessian.spatialPositiveSide 0 := by
    have hx' : 0≤x 0 := hx
    change 0 < (x+(ε/2) • spatialDirection (0:SpatialIndex)) 0
    simp [spatialDirection]
    linarith
  exact hy.2 (hpos ⟨hy.1,hp⟩)

/-- Smoothness within the original closed manifold domain implies ordinary
one-sided regularity of its coordinate profile, for every finite order. -/
theorem one_sided_regularity_of_contMDiffOn {m:ℕ} (c : SmoothCoordinateChart M)
    {D : Set M} {F : M→ℝ} {U : Set SpatialPoint}
    (hU : IsOpen U) (ht : U ⊆ c.chart.target) (hD : IsClosed D)
    (hpos : MapsTo c.chart.symm (U ∩ CompactFlatHessian.spatialPositiveSide 0) D)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) m F D) :
    ContDiffOn ℝ m (F ∘ c.chart.symm) (FlatSeeley.upper ∩ U) := by
  exact (hf.comp (c.inverse_smooth.of_le (by simp) |>.mono (inter_subset_right.trans ht))
    (closed_half_patch_maps_to_truncation c hU ht hD hpos)).contDiffOn

/-- The physical regularity assumptions at interior points of the truncation
follow directly from regularity of the field within the truncation. -/
theorem contMDiffAt_of_truncation_regularity {m:ℕ} {D:Set M} {F:M→ℝ}
    (h : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) m F D) {p:M} (hp:p∈interior D) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) m F p :=
  (h p (interior_subset hp)).contMDiffAt (mem_interior_iff_mem_nhds.mp hp)
end JSPPenrose.FixedAxisFreezing
