module
public import ActualOuterSpherePatch
import all ActualOuterSpherePatch
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.OuterAtlas
open Filter Manifold Metric Matrix Set SmoothCoordinateChart ArtificialSphereCoordinates NeumannReflection
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem exists_local_flattening
    (endChart : SmoothCoordinateChart M) (radius : ℝ) (hradius : 0<radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius) (hcenterTarget : center ∈ endChart.chart.target) :
    ∃ chart : SmoothCoordinateChart M, ∃ coordinateRadius : ℝ,
      0 < coordinateRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) coordinateRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source,
        ‖endChart.chart point‖ < radius ↔ 0 < chart.chart point 0) ∧
      (∀ point ∈ chart.chart.source,
        ‖endChart.chart point‖ = radius ↔ chart.chart point 0 = 0) := by
  let rotation := rotateToPole radius center
  have hrotationCenter : rotation center = pole radius :=
    rotateToPole_center hradius.le hcenter
  obtain ⟨localFlatten, hpoleSource, _, hflattenFormula, hforward, hinverse⟩ :=
    exists_smooth_local_inverse isOpen_univ (flatten_contDiff radius).contDiffOn (mem_univ (pole radius))
      (ContinuousLinearEquiv.refl ℝ SpatialPoint) (flatten_hasFDerivAt_pole hradius)
  let euclideanChange := rotation.toHomeomorph.toOpenPartialHomeomorph.trans localFlatten
  have heuclideanForward : ContDiffOn ℝ ∞ euclideanChange euclideanChange.source := by
    change ContDiffOn ℝ ∞ (localFlatten ∘ rotation) _
    exact hforward.comp rotation.toContinuousLinearEquiv.contDiff.contDiffOn
      (fun _ hpoint => hpoint.2)
  have heuclideanInverse : ContDiffOn ℝ ∞ euclideanChange.symm euclideanChange.target := by
    change ContDiffOn ℝ ∞ (rotation.symm ∘ localFlatten.symm) _
    exact rotation.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hinverse.mono inter_subset_left)
  let chart := endChart.changeCoordinates euclideanChange.symm
    heuclideanInverse heuclideanForward
  have hsource : chart.chart.source ⊆ endChart.chart.source := inter_subset_left
  have hcenterSource : endChart.chart.symm center ∈ chart.chart.source := by
    change endChart.chart.symm center ∈ endChart.chart.source ∧
      endChart.chart (endChart.chart.symm center) ∈ euclideanChange.source
    refine ⟨endChart.chart.map_target hcenterTarget, ?_⟩
    change endChart.chart (endChart.chart.symm center) ∈ (univ : Set SpatialPoint) ∧
      rotation (endChart.chart (endChart.chart.symm center)) ∈ localFlatten.source
    rw [endChart.chart.right_inv hcenterTarget, hrotationCenter]
    exact ⟨mem_univ _, hpoleSource⟩
  have hchartNormal (point : M) :
      chart.chart point 0 = radialDefect radius (rotation (endChart.chart point)) := by
    change localFlatten (rotation (endChart.chart point)) 0 = _
    rw [hflattenFormula, flatten_normal]
  have hchartCenter : chart.chart (endChart.chart.symm center) = 0 := by
    change localFlatten (rotation (endChart.chart (endChart.chart.symm center))) = 0
    rw [endChart.chart.right_inv hcenterTarget, hrotationCenter, hflattenFormula, flatten_pole hradius]
  have hzeroTarget : (0 : SpatialPoint) ∈ chart.chart.target := by
    rw [← hchartCenter]
    exact chart.chart.map_source hcenterSource
  obtain ⟨coordinateRadius, hcoordinateRadius, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (chart.chart.open_target.mem_nhds hzeroTarget)
  refine ⟨chart, coordinateRadius, hcoordinateRadius, hcenterSource, hchartCenter,
    hball, hsource, ?_, ?_⟩
  · intro point hpoint
    rw [hchartNormal, radialDefect_positive_iff hradius, rotation.norm_map]
  · intro point _hpoint
    rw [hchartNormal, radialDefect_zero_iff hradius, rotation.norm_map]
private theorem exists_local_orthogonal_chart
    (data : SmoothInitialData M) (endChart : SmoothCoordinateChart M)
    (radius : ℝ) (hradius : 0<radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius) (hcenterTarget : center∈endChart.chart.target) :
    ∃ chart : SmoothCoordinateChart M, ∃ coordinateRadius : ℝ,
      0 < coordinateRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) coordinateRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source,
        ‖endChart.chart point‖ < radius ↔ 0 < chart.chart point 0) ∧
      (∀ point ∈ chart.chart.source,
        ‖endChart.chart point‖ = radius ↔ chart.chart point 0 = 0) ∧
      (∀ point ∈ chart.chart.target, point 0 = 0 →
        (∀ row, row ≠ 0 → (chart.metricInCoordinates data point)⁻¹ row 0 = 0) ∧
        (∀ column, column ≠ 0 → (chart.metricInCoordinates data point)⁻¹ 0 column = 0)) := by
  obtain ⟨original, _oldRadius, _hOldRadius, hcenterSource, hcenterZero,
      _hOldBall, hsource, hside, hface⟩ :=
    exists_local_flattening endChart radius hradius center hcenter hcenterTarget
  have hzero : original.chart (endChart.chart.symm center) 0 = 0 := by
    rw [hcenterZero] <;> rfl
  obtain ⟨chart, hnewSource, hnewCenter, hnewSubset, hnormal, hmixed⟩ :=
    original.exists_orthogonalized_chart data (endChart.chart.symm center) hcenterSource hzero
  have hnewZero : chart.chart (endChart.chart.symm center) = 0 := hnewCenter.trans hcenterZero
  have hzeroTarget : (0 : SpatialPoint) ∈ chart.chart.target := by
    rw [← hnewZero]
    exact chart.chart.map_source hnewSource
  obtain ⟨coordinateRadius, hcoordinateRadius, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (chart.chart.open_target.mem_nhds hzeroTarget)
  refine ⟨chart, coordinateRadius, hcoordinateRadius, hnewSource, hnewZero, hball,
    hnewSubset.trans hsource, ?_, ?_, hmixed⟩
  · intro point hpoint
    rw [hnormal point hpoint]
    exact hside point (hnewSubset hpoint)
  · intro point hpoint
    rw [hnormal point hpoint]
    exact hface point (hnewSubset hpoint)

/-- A single local end chart suffices for normalized coordinates at its spherical cut. The ambient manifold may have arbitrarily many ends. -/
theorem exists_normalized_local_sphere_patch (data : SmoothInitialData M) (endChart : SmoothCoordinateChart M)
    (radius : ℝ) (hradius : 0<radius) (center : SpatialPoint) (hcenter : ‖center‖=radius)
    (hcenterTarget : center∈endChart.chart.target) :
    ∃ c : SmoothCoordinateChart M,
      endChart.chart.symm center ∈ c.chart.source ∧ c.chart (endChart.chart.symm center) = 0 ∧
      c.chart.symm 0=endChart.chart.symm center ∧ c.metricInCoordinates data 0=1 ∧
      c.chart.source⊆endChart.chart.source ∧
      (∀ y∈c.chart.target, (‖endChart.chart (c.chart.symm y)‖<radius ↔ 0<y 0) ∧
        (‖endChart.chart (c.chart.symm y)‖≤radius ↔ 0≤y 0) ∧
        (‖endChart.chart (c.chart.symm y)‖=radius ↔ y 0=0)) ∧
      ∀ e Rmax : ℝ, 0<e → 0<Rmax → ∃ R> (0:ℝ), R≤Rmax ∧
        closedBall (0:SpatialPoint) (2*R)⊆c.chart.target ∧
        ∀ y∈closedBall (0:SpatialPoint) (2*R), ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤e := by
  obtain ⟨b,_,_,hp,hp0,hregion,hend,hpos,hface,hmix⟩ :=
    exists_local_orthogonal_chart data endChart radius hradius center hcenter hcenterTarget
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
  have hclosed (x : M) (hx : x∈b.chart.source) : ‖endChart.chart x‖≤radius ↔ 0≤b.chart x 0 := by
    constructor
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact ((hpos x hx).mp h).le
      · exact ((hface x hx).mp h).ge
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact ((hpos x hx).mpr h).le
      · exact ((hface x hx).mpr h.symm).le

  refine ⟨c,hcP,hcP0,hP0,hmetric,hend',?_,?_⟩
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
#print axioms JSPPenrose.OuterAtlas.exists_normalized_local_sphere_patch
