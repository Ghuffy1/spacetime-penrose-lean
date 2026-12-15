module
public import SecondCoefficients
public import ProfileEstimates.HomotopyInteriorHeight
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart GradientPhase
open EllipticPdes EllipticPdes.Sobolev
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem original_second_flux_component (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0<scale) (f Z : SpatialPoint → ℝ) (K : TensorField) (x : SpatialPoint)
    (hx : x∈c.chart.target) (k : SpatialIndex) :
    (originalSecondCoefficient c data scale hs f Z x (_root_.gradient Z x)+originalSecondDrift c data scale s hs f Z K x) k =
      canonicalCoordinateFlux c data scale s hs f Z K k x := by
  let g := c.metricInCoordinates data
  let j := joinChartJet g f Z x
  let H := (g x)⁻¹
  let ρ := c.volumeDensity data x
  let w := conformalWeight H scale hs j
  let v := _root_.gradient Z x
  let P := chartDeficitPrincipal c data scale hs f Z x
  have hv (i : SpatialIndex) : v i=partialDerivative i Z x := gradient_coordinate_apply Z x i
  have hP : (P v) k=∑ i, (ρ*chartHeightAxial c data scale hs Z f x i k/2)*v i := by
    change ((∑ k : SpatialIndex, (∑ i : SpatialIndex, (ρ*chartHeightAxial c data scale hs Z f x i k/2) •
      (EuclideanSpace.proj i : SpatialPoint →L[ℝ] ℝ)).smulRight (spatialDirection k)) v) k = _
    simp only [sum_apply,ContinuousLinearMap.smulRight_apply,smul_apply,EuclideanSpace.proj,smul_eq_mul]
    fin_cases k <;> simp [spatialDirection,Fin.sum_univ_three]
  have ha := chart_axial_eq_trace_principal c data scale hs f Z x hx
  change (((8*w) • P) v+ρ • fluxVector (vectorLoad H (K x) scale hs s j)) k =
    ρ*(w*∑ i,tracePrincipal H scale hs j i k*(4*partialDerivative i Z x)+vectorLoad H (K x) scale hs s j k)
  simp only [smul_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,fluxVector_apply,hP,hv]
  have hm (i k : SpatialIndex) : chartHeightAxial c data scale hs Z f x i k = tracePrincipal H scale hs j i k :=
    congrFun (congrFun ha i) k
  simp only [hm,Fin.sum_univ_three]; ring

theorem original_second_coefficients_continuous (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0<scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U⊆c.chart.target)
    (f Z : SpatialPoint → ℝ) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 Z U) :
    ContinuousOn (originalSecondCoefficient c data scale hs f Z) U ∧
    ContinuousOn (originalSecondDrift c data scale s hs f Z (c.tensorInCoordinates data)) U := by
  let K := c.tensorInCoordinates data
  let G := fun y => (c.metricInCoordinates data y)⁻¹
  let j := joinChartJet (c.metricInCoordinates data) f Z
  have hG : ContinuousOn G U := fun y hy =>
    (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (hu hy))
      (c.metricInCoordinates_posDef data (hu hy)).det_pos.ne').continuousAt.continuousWithinAt
  have hK : ContinuousOn K U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k => fun y hy =>
    (chart_prepared_tensor_regular c data y (hu hy) i k).continuousAt.continuousWithinAt
  have hj := chart_jet_continuousOn c data ho hu f Z hf hz
  have hρ := (c.volumeDensity_continuousOn data).mono hu
  have hw : ContinuousOn (fun y => conformalWeight (G y) scale hs (j y)) U :=
    continuousOn_iff_continuous_domRestrict.mpr ((continuous_scalar_fields (fun y : U => G y) (fun y => j y)
      scale hs (continuousOn_iff_continuous_domRestrict.mp hG) (continuousOn_iff_continuous_domRestrict.mp hj)).2.2.2.1)
  have hv : ContinuousOn (fun y => vectorLoad (G y) (K y) scale hs s (j y)) U :=
    continuousOn_iff_continuous_domRestrict.mpr ((continuous_vector_tensor_fields (fun _ : U => 0)
      (fun y => G y) (fun y => K y) (fun y => j y) scale hs (fun _ => s) continuous_const
      (continuousOn_iff_continuous_domRestrict.mp hG) (continuousOn_iff_continuous_domRestrict.mp hK)
      (continuousOn_iff_continuous_domRestrict.mp hj) continuous_const).2.2.2.2.2.1)
  have hP := (physical_deficit_coefficients_continuous c data scale 0 0 hs ho hu f Z hf hz).1
  constructor
  · exact fun y hy => ((continuousWithinAt_const (b:=(8:ℝ))).mul (hw y hy)).smul (hP y hy)
  · have hd : ContinuousOn (fun x => fluxVector (vectorLoad (G x) (K x) scale hs s (j x))) U :=
      continuousOn_finsetSum _ fun i _ => (((continuous_apply i).comp_continuousOn hv).smul continuousOn_const)
    exact fun y hy => (hρ y hy).smul (hd y hy)

/-- A physical solution of the original mixed equation yields the exact weak
divergence equation on each interior ball, with the physical second field as its
representative, the actual drift, and the original signed density-weighted source. -/
theorem original_second_weak_on_ball (D : Set M) (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (scale s δ τ ε size : ℝ) (hs : 0<scale) (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hweak : InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty)
    (hint : c.chart.source ⊆ (𝓡∂ 3).interior M)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U⊆c.chart.target)
    (center : SpatialPoint) (r : ℝ) (hc : closedBall center r⊆U)
    (hD : ∀ x∈ball center r, c.chart.symm x∈interior D ∩ (𝓡∂ 3).interior M)
    (hf : ContDiffOn ℝ 2 (F ∘ c.chart.symm) U) (hz : ContDiffOn ℝ 1 (Z ∘ c.chart.symm) U) :
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let K := c.tensorInCoordinates data
    let A := originalSecondCoefficient c data scale hs f z
    let B := originalSecondDrift c data scale s hs f z K
    let S := canonicalCoordinateBulk c data scale s δ τ ε size hs f z K (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty
    ∀ t : testFunctions (ball center r), (∫ y in ball center r, inner ℝ (A y (_root_.gradient z y)+B y)
      (_root_.gradient (t : SpatialPoint → ℝ) y)) = ∫ y in ball center r, -S y * (t : SpatialPoint → ℝ) y := by
  intro f z K A B S t
  let O := ball center r
  let J := closedBall center r
  have hOU : O⊆U := ball_subset_closedBall.trans hc
  have ht := hweak c hint O isOpen_ball (hOU.trans hu) hD t t.prop.1 t.prop.2.1 t.prop.2.2
  obtain ⟨hA,hB⟩ := original_second_coefficients_continuous c data scale s hs ho hu f z hf hz
  have hg : ContinuousOn (_root_.gradient z) U := fun y hy =>
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp
      (((hz.contDiffAt (ho.mem_nhds hy)).fderiv_right (m:=0) (by norm_num)).continuousAt)).continuousWithinAt
  let flux := fun y => A y (_root_.gradient z y)+B y
  have hflux : ContinuousOn flux U := (hA.clm_apply hg).add hB
  have hfc (y) (hy : y∈U) (i) : flux y i=canonicalCoordinateFlux c data scale s hs f z K i y :=
    original_second_flux_component c data scale s hs f z K y (hu hy) i
  have htD (i : SpatialIndex) : Continuous (partialDerivative i (t:SpatialPoint → ℝ)) :=
    (t.prop.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi (i : SpatialIndex) (_ : i∈Finset.univ) :
      IntegrableOn (fun y => flux y i * partialDerivative i (t:SpatialPoint → ℝ) y) O := by
    have hi' : ContinuousOn (fun y => flux y i) U := (EuclideanSpace.proj i).continuous.comp_continuousOn hflux
    exact ((((hi'.mul (htD i).continuousOn).mono hc).integrableOn_compact (isCompact_closedBall _ _))).mono_set ball_subset_closedBall
  calc
    _ = ∫ y in O, ∑ i, flux y i*partialDerivative i (t:SpatialPoint → ℝ) y := by
      apply setIntegral_congr_fun measurableSet_ball
      intro y _
      simp only [flux,PiLp.inner_apply,Real.inner_apply,gradient_coordinate_apply,mul_comm]
    _ = ∑ i, ∫ y in O, flux y i*partialDerivative i (t:SpatialPoint → ℝ) y := integral_finsetSum _ hi
    _ = _ := by
      apply Eq.trans _ ht
      apply Finset.sum_congr rfl
      intro i _
      exact setIntegral_congr_fun measurableSet_ball (fun y hy => by rw [hfc y (hOU hy) i])

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.original_second_weak_on_ball
