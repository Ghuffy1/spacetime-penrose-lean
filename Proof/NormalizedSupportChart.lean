import PhysicalChartCeiling

/-! Choose background balls near the compact tensor support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Metric Filter Manifold FixedAxisFreezing SmoothCoordinateChart
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem normalized_interior_source_chart (data : SmoothInitialData M) (D : Set M) (p : M)
    (hp : p∈interior D) (hi : (𝓡∂ 3).IsInteriorPoint p) (ρ : M → ℝ)
    (hc : Continuous ρ) (pos : 0<ρ p) :
    ∃ c : SmoothCoordinateChart M, p∈c.chart.source ∧ c.chart p=0 ∧
      ∃ r>(0:ℝ), ∃ U : Set SpatialPoint, IsOpen U ∧ U⊆c.chart.target ∧ MapsTo c.chart.symm U (interior D) ∧
      closedBall (0:SpatialPoint) (2*r)⊆U ∧ ∀ y∈closedBall (0:SpatialPoint) (2*r),
        c.volumeDensity data y∈Icc (1/2:ℝ) 2 ∧ ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤1/2 ∧
        ρ p/2≤ρ (c.chart.symm y) := by
  obtain ⟨c,_,h0,back,src,p0,hg,_,_⟩ :=
    exists_slope_aligned_normal_chart data (fun _ : M => (0:ℝ)) p hi mdifferentiableAt_const
  let T := c.chart.target ∩ c.chart.symm ⁻¹' interior D
  have openT : IsOpen T := c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target isOpen_interior
  have inT : (0:SpatialPoint)∈T := ⟨h0,by simpa only [mem_preimage,back] using hp⟩
  have center : Elliptic.matrixCLM (c.metricInCoordinates data 0)⁻¹=1 := by simp [hg,Elliptic.matrixCLM]
  have con : ContinuousAt (fun y => Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹) 0 :=
    RegularizedNorm.matrixOperatorMap.continuous.continuousAt.comp
      (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data h0)
        (c.metricInCoordinates_posDef data h0).det_pos.ne').continuousAt
  have close : ∀ᶠ y in 𝓝 (0:SpatialPoint), ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖<1/2 := by
    have h := con.tendsto.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))
    simpa only [mem_ball,dist_eq_norm,center] using h
  have J : c.volumeDensity data 0=1 := by simp [volumeDensity,hg]
  have jrange : ∀ᶠ y in 𝓝 (0:SpatialPoint), c.volumeDensity data y∈Ioo (1/2:ℝ) 2 :=
    (c.volumeDensity_contDiffAt data h0).continuousAt.tendsto.eventually
      (Ioo_mem_nhds (by rw [J]; norm_num) (by rw [J]; norm_num))
  have rhoC : ContinuousAt (ρ ∘ c.chart.symm) 0 := hc.continuousAt.comp
    (c.chart.continuousOn_symm.continuousAt (c.chart.open_target.mem_nhds h0))
  have rho0 : ρ p/2<(ρ ∘ c.chart.symm) 0 := by simpa only [Function.comp_apply,back] using half_lt_self pos
  have floor : ∀ᶠ y in 𝓝 (0:SpatialPoint), ρ p/2<ρ (c.chart.symm y) :=
    rhoC.tendsto.eventually (Ioi_mem_nhds rho0)
  obtain ⟨t,ht,hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (openT.mem_nhds inT) (jrange.and (close.and floor)))
  let r := t/4
  have hr : 0<r := by dsimp [r]; positivity
  have sub : closedBall (0:SpatialPoint) (2*r)⊆ball 0 t := closedBall_subset_ball (by dsimp [r]; linarith)
  refine ⟨c,src,p0,r,hr,ball 0 t,isOpen_ball,fun y hy => (hball hy).1.1,fun y hy => (hball hy).1.2,sub,?_⟩
  intro y hy
  obtain ⟨j,a,h⟩ := (hball (sub hy)).2
  exact ⟨⟨j.1.le,j.2.le⟩,a.le,h.le⟩

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.normalized_interior_source_chart
