module
public import OuterMetricChart
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.OuterAtlas
open Filter Metric Set Matrix Manifold SmoothCoordinateChart NeumannReflection
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

private theorem covariant_mixed_zero {g : CovariantTensor} (h : g.PosDef)
    (hc : ∀ i : SpatialIndex, i≠0 → g⁻¹ i 0=0) (hr : ∀ i : SpatialIndex, i≠0 → g⁻¹ 0 i=0) :
    ∀ i j : SpatialIndex, ¬(i=0 ↔ j=0) → g i j=0 := by
  have hd : IsUnit g.det := isUnit_iff_ne_zero.mpr h.det_pos.ne'
  have nz : g⁻¹ 0 0≠0 := (show 0<g⁻¹ 0 0 from h.inv.diag_pos).ne'
  have column (i : SpatialIndex) (hi : i≠0) : g i 0=0 := by
    have e := congrFun (congrFun (Matrix.mul_nonsing_inv g hd) i) 0
    rw [Matrix.mul_apply,Matrix.one_apply_ne hi] at e
    have one : (∑ k, g i k*g⁻¹ k 0) = g i 0*g⁻¹ 0 0 := by
      apply Finset.sum_eq_single 0
      · intro j _ hne
        rw [hc j hne,mul_zero]
      · simp
    exact (mul_eq_zero.mp (one.symm.trans e)).resolve_right nz
  intro i j hmix
  by_cases hi : i=0
  · subst i
    have hj : j≠0 := fun h => hmix (by simp [h])
    have e := congrFun (congrFun (Matrix.nonsing_inv_mul g hd) 0) j
    rw [Matrix.mul_apply,Matrix.one_apply_ne (Ne.symm hj)] at e
    have one : (∑ k, g⁻¹ 0 k*g k j) = g⁻¹ 0 0*g 0 j := by
      apply Finset.sum_eq_single 0
      · intro k _ hk
        rw [hr k hk,zero_mul]
      · simp
    exact (mul_eq_zero.mp (one.symm.trans e)).resolve_left nz
  · have hj : j=0 := by by_contra hj; exact hmix (by simp [hi,hj])
    simpa [hj] using column i hi

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem mem_compl_outerTail_iff_norm_le (endChart : AsymptoticEnd M)
    {radius : ℝ} (hlarge : endChart.radius ≤ radius) {point : M}
    (hpoint : point ∈ endChart.chart.source) :
    point ∈ (endChart.outerTail radius)ᶜ ↔ ‖endChart.chart point‖ ≤ radius := by
  constructor
  · intro hmember
    apply le_of_not_gt
    intro hnorm
    exact hmember ⟨endChart.chart point, hnorm, endChart.chart.left_inv hpoint⟩
  · intro hnorm
    rintro ⟨coordinate, hcoordinate, hequal⟩
    have htarget : coordinate ∈ endChart.chart.target := by
      rw [endChart.chart_target]
      exact hlarge.trans_lt hcoordinate
    have hgreater : radius < ‖endChart.chart point‖ := by
      rw [← hequal, endChart.chart.right_inv htarget]
      exact hcoordinate
    exact (not_lt_of_ge hnorm) hgreater


private theorem sphere_chart_mem_closed_truncation_iff
    (endChart : AsymptoticEnd M) (radius : ℝ) (hlarge : endChart.radius < radius)
    (chart : SmoothCoordinateChart M) (hsource : chart.chart.source ⊆ endChart.chart.source)
    (hpositive : ∀ point ∈ chart.chart.source,
      point ∈ interior (endChart.outerTail radius)ᶜ ↔ 0 < chart.chart point 0)
    (hface : ∀ point ∈ chart.chart.source,
      ‖endChart.chart point‖ = radius ↔ chart.chart point 0 = 0) :
    ∀ point ∈ chart.chart.source,
      point ∈ (endChart.outerTail radius)ᶜ ↔ 0 ≤ chart.chart point 0 := by
  intro point hpoint
  constructor
  · intro hmember
    have hnorm := (mem_compl_outerTail_iff_norm_le endChart hlarge.le (hsource hpoint)).mp hmember
    rcases lt_or_eq_of_le hnorm with hstrict | hequal
    · have hinterior := (ArtificialSphereCoordinates.mem_truncation_iff_norm_lt
        endChart (endChart.radius_pos.trans hlarge) hlarge.le (hsource hpoint)).mpr hstrict
      exact ((hpositive point hpoint).mp hinterior).le
    · exact le_of_eq ((hface point hpoint).mp hequal).symm
  · intro hnonnegative
    rcases lt_or_eq_of_le hnonnegative with hstrict | hequal
    · exact interior_subset ((hpositive point hpoint).mpr hstrict)
    · exact (mem_compl_outerTail_iff_norm_le endChart hlarge.le (hsource hpoint)).mpr
        ((hface point hpoint).mpr hequal.symm).le

/-- At a true truncation sphere, the normalized chart retains the exact positive side and zero face. The chart is fixed before any distortion or radius request. -/
theorem exists_normalized_outer_sphere_patch (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius) (center : SpatialPoint) (hcenter : ‖center‖=radius) :
    ∃ c : SmoothCoordinateChart M,
      endChart.chart.symm center ∈ c.chart.source ∧ c.chart (endChart.chart.symm center) = 0 ∧
      c.chart.symm 0=endChart.chart.symm center ∧ c.metricInCoordinates data 0=1 ∧
      c.chart.source⊆endChart.chart.source ∧ c.chart.source⊆(𝓡∂ 3).interior M ∧
      (∀ y∈c.chart.target, (c.chart.symm y∈interior (endChart.outerTail radius)ᶜ ↔ 0<y 0) ∧
        (c.chart.symm y∈(endChart.outerTail radius)ᶜ ↔ 0≤y 0) ∧
        (‖endChart.chart (c.chart.symm y)‖=radius ↔ y 0=0)) ∧
      ∀ e Rmax : ℝ, 0<e → 0<Rmax → ∃ R> (0:ℝ), R≤Rmax ∧
        closedBall (0:SpatialPoint) (2*R)⊆c.chart.target ∧
        ∀ y∈closedBall (0:SpatialPoint) (2*R), ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤e := by
  obtain ⟨b,_,_,hp,hp0,hregion,hend,hpos,hface,hmix⟩ :=
    ArtificialSphereCoordinates.exists_orthogonalized_sphere_chart data endChart radius hlarge center hcenter
  let p := endChart.chart.symm center
  have h0 : (0:SpatialPoint)∈b.chart.target := hp0 ▸ b.chart.map_source hp
  let g := b.metricInCoordinates data 0
  have hg : g.PosDef := b.metricInCoordinates_posDef data h0
  let L := faceMetricWhitening g hg
  let c := b.outerNormalizeCenter data 0 h0
  have hm := covariant_mixed_zero hg (hmix 0 h0 (by simp)).1 (hmix 0 h0 (by simp)).2
  have hcSource : c.chart.source=b.chart.source := b.outerLinearChange_source _ _
  have hcP : p∈c.chart.source := hcSource.symm ▸ hp
  have hcP0 : c.chart p=0 := by
    change L (b.chart (endChart.chart.symm center)-0)=0
    rw [hp0,sub_zero,map_zero]
  have hP0 : c.chart.symm 0=p := hcP0 ▸ c.chart.left_inv hcP
  have hmetric : c.metricInCoordinates data 0=1 := b.outerNormalizeCenter_metric data 0 h0
  have hc0 : (0:SpatialPoint)∈c.chart.target := hcP0 ▸ c.chart.map_source hcP
  have hend' : c.chart.source⊆endChart.chart.source := hcSource ▸ hend
  have hclosed := sphere_chart_mem_closed_truncation_iff endChart radius hlarge b hend hpos hface
  refine ⟨c,hcP,hcP0,hP0,hmetric,hend',hend'.trans endChart.source_subset_interior,?_,?_⟩
  · intro y hy
    let x := c.chart.symm y
    have hx : x∈c.chart.source := c.chart.map_target hy
    have hb : x∈b.chart.source := hcSource ▸ hx
    have e : L (b.chart x)=y := by
      have he := c.chart.right_inv hy
      change L (b.chart x-0)=y at he
      simpa only [sub_zero] using he
    have hh := faceMetricWhitening_preserves_upper 0 g hg hm (b.chart x)
    change (0 < L (b.chart x) 0 ↔ 0 < b.chart x 0) ∧ _ at hh
    rw [show L (b.chart x)=y from e] at hh
    exact ⟨(hpos x hb).trans hh.1.symm,(hclosed x hb).trans hh.2.1.symm,
      (hface x hb).trans hh.2.2.symm⟩
  · intro e Rmax he hmax
    let A : TensorField := fun y => (c.metricInCoordinates data y)⁻¹
    let E : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
      (Matrix.toEuclideanCLM (n:=SpatialIndex) (𝕜:=ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
    have hA : ContinuousAt A 0 :=
      (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data hc0)
        (c.metricInCoordinates_posDef data hc0).det_pos.ne').continuousAt
    have hnear : ∀ᶠ x in 𝓝 (0:SpatialPoint), ‖E (A x)-1‖<e := by
      apply ((E.continuous.continuousAt.comp hA).sub continuousAt_const).norm.eventually_lt continuousAt_const
      change ‖E ((c.metricInCoordinates data 0)⁻¹)-1‖<e
      simpa [hmetric,E,Elliptic.matrixCLM] using he
    have hgood : c.chart.target ∩ {x | ‖E (A x)-1‖<e} ∈ 𝓝 (0:SpatialPoint) := inter_mem (c.chart.open_target.mem_nhds hc0) hnear
    obtain ⟨d,hd,hdsub⟩ := Metric.mem_nhds_iff.mp hgood
    let R := min Rmax (d/4)
    have hR : 0<R := lt_min hmax (by positivity)
    have hRd := min_le_right Rmax (d/4)
    have sub : closedBall (0:SpatialPoint) (2*R)⊆ball 0 d := closedBall_subset_ball (by dsimp only [R]; linarith)
    exact ⟨R,hR,min_le_left _ _,fun y hy => (hdsub (sub hy)).1,fun y hy => (hdsub (sub hy)).2.le⟩

end JSPPenrose.OuterAtlas
#print axioms JSPPenrose.OuterAtlas.exists_normalized_outer_sphere_patch
