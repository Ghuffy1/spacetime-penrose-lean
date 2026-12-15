module
public import ActualOuterSpherePatch
public import TwoEndedOuterSpherePatch
import all ActualOuterSpherePatch
import all LocalOuterSpherePatch
import all OuterBoundaryWhitening
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.OuterAtlas
open Filter Manifold Metric Matrix Set SmoothCoordinateChart ArtificialSphereCoordinates NeumannReflection
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]


private def faceBlock (A : CovariantTensor) : Prop :=
  ∀ i j : SpatialIndex, ¬(i=0 ↔ j=0) → A i j=0

private theorem faceBlock_mul {A B : CovariantTensor} (ha : faceBlock A) (hb : faceBlock B) :
    faceBlock (A*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i=0 ↔ k=0
  · rw [hb k j (fun he => h (hk.trans he)),mul_zero]
  · rw [ha i k hk,zero_mul]

private theorem faceBlock_inv {A : CovariantTensor} (hp : A.PosDef) (hb : faceBlock A) :
    faceBlock A⁻¹ := by
  have h := Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  apply covariant_mixed_zero hp.inv
  · intro i hi; rw [h]; exact hb i 0 (by simp [hi])
  · intro k hk; rw [h]; exact hb 0 k (by simp [hk])

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem normalized_metric_mixed_zero (b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (h0 : (0:SpatialPoint)∈b.chart.target)
    (hb : ∀ x∈b.chart.target,x 0=0 → (∀ i:SpatialIndex, i≠0 → (b.metricInCoordinates data x)⁻¹ i 0=0) ∧
      (∀ k:SpatialIndex,k≠0 → (b.metricInCoordinates data x)⁻¹ 0 k=0))
    {y : SpatialPoint} (hy : y∈(b.outerNormalizeCenter data 0 h0).chart.target) (hp : y 0=0) :
    faceBlock (((b.outerNormalizeCenter data 0 h0).metricInCoordinates data y)⁻¹) := by
  let g := b.metricInCoordinates data 0
  have hg : g.PosDef := b.metricInCoordinates_posDef data h0
  let L := faceMetricWhitening g hg
  let d := BoundaryShear.derivativeMatrix L.symm.toContinuousLinearMap
  have hgB : faceBlock g := covariant_mixed_zero hg (hb 0 h0 (by simp)).1 (hb 0 h0 (by simp)).2
  have hT := (IsStrictlyPositive.sqrt g hg.isStrictlyPositive).posDef
  have he : d=(CFC.sqrt g)⁻¹ := by
    ext i k
    rw [show d i k = L.symm (spatialDirection k) i from BoundaryShear.derivativeMatrix_apply ..,
      faceMetricWhitening_inverse_apply]
    simp [Elliptic.matrixCLM_apply,spatialDirection]
  have hd : faceBlock d := he ▸ faceBlock_inv hT (face_sqrt_mixed_zero 0 g hgB)
  have hdt : faceBlock dᵀ := fun i k h => hd k i (fun e => h e.symm)
  have ht := (b.outerLinearChange_target 0 L.symm y).mp hy
  rw [add_zero] at ht
  have hplane : (L.symm y) 0=0 := by
    have hh := (faceMetricWhitening_preserves_upper 0 g hg hgB (L.symm y)).2.2
    change (L (L.symm y) 0=0 ↔ L.symm y 0=0) at hh
    exact hh.mp (by simpa using hp)
  have hmx := hb _ ht hplane
  have hg' : faceBlock (b.metricInCoordinates data (L.symm y)) :=
    covariant_mixed_zero (b.metricInCoordinates_posDef data ht) hmx.1 hmx.2
  apply faceBlock_inv ((b.outerNormalizeCenter data 0 h0).metricInCoordinates_posDef data hy)
  change faceBlock ((b.outerLinearChange 0 L.symm).metricInCoordinates data y)
  rw [b.outerLinearChange_metric data 0 L.symm y hy,add_zero]
  exact faceBlock_mul (faceBlock_mul hdt hg') hd

/-- A single local end chart suffices for normalized coordinates at its spherical cut. The ambient manifold may have arbitrarily many ends. -/
theorem exists_normalized_local_sphere_patch_with_orthogonality (data : SmoothInitialData M) (endChart : SmoothCoordinateChart M)
    (radius : ℝ) (hradius : 0<radius) (center : SpatialPoint) (hcenter : ‖center‖=radius)
    (hcenterTarget : center∈endChart.chart.target) :
    ∃ c : SmoothCoordinateChart M,
      endChart.chart.symm center ∈ c.chart.source ∧ c.chart (endChart.chart.symm center) = 0 ∧
      c.chart.symm 0=endChart.chart.symm center ∧ c.metricInCoordinates data 0=1 ∧
      c.chart.source⊆endChart.chart.source ∧
      (∀ y∈c.chart.target, (‖endChart.chart (c.chart.symm y)‖<radius ↔ 0<y 0) ∧
        (‖endChart.chart (c.chart.symm y)‖≤radius ↔ 0≤y 0) ∧
        (‖endChart.chart (c.chart.symm y)‖=radius ↔ y 0=0)) ∧
      (∀ y∈c.chart.target, y 0=0 → ∀ i j : SpatialIndex, ¬(i=0 ↔ j=0) →
        (c.metricInCoordinates data y)⁻¹ i j=0) ∧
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

  refine ⟨c,hcP,hcP0,hP0,hmetric,hend',?_,?_,?_⟩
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
  · exact fun y hy hp => normalized_metric_mixed_zero b data h0 hmix hy hp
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

/-- Either outer sphere of a double truncated in two disjoint smooth end charts has an actual metric-normalized patch. No global one-endedness of the ambient manifold is used. -/
theorem exists_two_ended_outer_sphere_patch_with_orthogonality (data : SmoothInitialData M)
    (thisEnd otherEnd : SmoothCoordinateChart M) (disjointEnds : Disjoint thisEnd.chart.source otherEnd.chart.source)
    (R Rother : ℝ) (hR : 0<R) (center : SpatialPoint) (hc : ‖center‖=R)
    (ht : center∈thisEnd.chart.target) :
    let D := twoEndTruncation thisEnd otherEnd R Rother
    ∃ c : SmoothCoordinateChart M,
      thisEnd.chart.symm center∈c.chart.source ∧ c.chart (thisEnd.chart.symm center)=0 ∧
      c.chart.symm 0=thisEnd.chart.symm center ∧ c.metricInCoordinates data 0=1 ∧
      c.chart.source⊆thisEnd.chart.source ∧
      (∀ y∈c.chart.target, (c.chart.symm y∈interior D ↔ 0<y 0) ∧
        (c.chart.symm y∈D ↔ 0≤y 0) ∧ (‖thisEnd.chart (c.chart.symm y)‖=R ↔ y 0=0)) ∧
      (∀ y∈c.chart.target, y 0=0 → ∀ i j : SpatialIndex, ¬(i=0 ↔ j=0) →
        (c.metricInCoordinates data y)⁻¹ i j=0) ∧
      ∀ e Rmax : ℝ, 0<e → 0<Rmax → ∃ r> (0:ℝ), r≤Rmax ∧
        closedBall (0:SpatialPoint) (2*r)⊆c.chart.target ∧
        ∀ y∈closedBall (0:SpatialPoint) (2*r), ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤e := by
  intro D
  have localDomain (x : M) (hx : x∈thisEnd.chart.source) : x∈D ↔ ‖thisEnd.chart x‖≤R := by
    have hother := Set.disjoint_left.mp disjointEnds hx
    change ¬((x∈thisEnd.chart.source ∧ R<‖thisEnd.chart x‖) ∨
      (x∈otherEnd.chart.source ∧ Rother<‖otherEnd.chart x‖)) ↔ ‖thisEnd.chart x‖≤R
    simp [hx,hother]
  have hImage : thisEnd.chart.IsImage D (closedBall (0:SpatialPoint) R) := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right] using (localDomain x hx).symm
  have hi := hImage.interior
  rw [interior_closedBall (0:SpatialPoint) hR.ne'] at hi
  obtain ⟨c,hm,hm0,h0,hg,hsrc,hface,hmixed,patch⟩ :=
    exists_normalized_local_sphere_patch_with_orthogonality data thisEnd R hR center hc ht
  refine ⟨c,hm,hm0,h0,hg,hsrc,?_,hmixed,patch⟩
  intro y hy
  have hx := hsrc (c.chart.map_target hy)
  obtain ⟨hpos,hclosed,hplane⟩ := hface y hy
  refine ⟨?_, (localDomain _ hx).trans hclosed,hplane⟩
  have h : c.chart.symm y∈interior D ↔ ‖thisEnd.chart (c.chart.symm y)‖<R := by
    simpa only [mem_ball,dist_zero_right] using (hi hx).symm
  exact h.trans hpos

end JSPPenrose.OuterAtlas
#print axioms JSPPenrose.OuterAtlas.exists_two_ended_outer_sphere_patch_with_orthogonality
