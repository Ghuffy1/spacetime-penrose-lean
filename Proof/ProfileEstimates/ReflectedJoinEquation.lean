module

public import ProfileEstimates.LocalHeightOperator
public import ProfileEstimates.ExteriorScalarCeiling

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Filter Set Matrix Metric MeasureTheory SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Manifold
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem chart_height_coefficients_regular (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (x : SpatialPoint) (hx : x ∈ U) (i k : SpatialIndex) :
    let t := c.profileHeightInChart data scale hs Z f
    let q := c.profileSlopeSquareInChart data f
    ContDiffAt ℝ 1 (fun y => chartHeightAxial c data scale hs Z f y i k) x ∧
      ContDiffAt ℝ 1 (chartFluxWeight c data scale hs Z f) x ∧
      ContDiffAt ℝ 1 (fun y => normSquareResponse (profileLapse scale) (t y) (q y)) x := by
  dsimp only
  let g := c.metricInCoordinates data
  let t := c.profileHeightInChart data scale hs Z f
  let q := c.profileSlopeSquareInChart data f
  let l := fun y => profileLapse scale (t y)
  let p := fun y => profileSlope scale (t y)
  let D := fun y => 1+(l y)^2*q y
  let R := fun y => normSquareResponse (profileLapse scale) (t y) (q y)
  let v := fun y => jetGradient g y (fderiv ℝ f y)
  have hfx := hf.contDiffAt (ho.mem_nhds hx)
  have ht := (c.profileHeightInChart_contDiffOn data scale hs ho hu hZ hf).contDiffAt (ho.mem_nhds hx)
  have hl : ContDiffAt ℝ 1 l x := ((profileLapse_contDiff scale).contDiffAt.of_le (m := 1) (by simp)).comp x ht
  have hp : ContDiffAt ℝ 1 p x := ((profileSlope_contDiff scale).contDiffAt.of_le (m := 1) (by simp)).comp x ht
  have hq := c.profileSlopeSquareInChart_contDiffAt data (hu hx) hfx
  have hq₀ : 0 ≤ q x := c.profileSlopeSquareInChart_nonneg data f (hu hx)
  have hD : ContDiffAt ℝ 1 D x := contDiffAt_const.add ((hl.pow 2).mul hq)
  have hDpos : 0 < D x := by dsimp only [D]; positivity
  have hR : ContDiffAt ℝ 1 R x := by
    have hv : ContDiffAt ℝ 1 (fun y => 4+p y*(1-(D y)⁻¹)) x :=
      contDiffAt_const.add (hp.mul (contDiffAt_const.sub (hD.inv hDpos.ne')))
    simpa only [R,normSquareResponse,logarithmicSlope_profileLapse,p,l,D] using
      (hv : ContDiffAt ℝ 1 (fun y => 4+p y*(1-(D y)⁻¹)) x)
  have hRpos : 0 < R x := normSquareResponse_pos _ (profileLapse_pos _) (profileLapse_monotone hs.le) _ _ hq₀
  have hinv := (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (hu hx))
    (c.metricInCoordinates_posDef data (hu hx)).det_pos.ne').of_le (m := 1) (by simp)
  have hcell (a b : SpatialIndex) : ContDiffAt ℝ 1 (fun y => (g y)⁻¹ a b) x := contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b
  have hfd := hfx.fderiv_right (m := 1) (by norm_num)
  have hv (a : SpatialIndex) : ContDiffAt ℝ 1 (fun y => v y a) x := by
    apply ContDiffAt.sum
    intro b _
    exact (hcell a b).mul (hfd.clm_apply contDiffAt_const)
  have hpr := ((hp.add (contDiffAt_const (c := (4:ℝ)))).div hR hRpos.ne').mul ((hl.pow 2).div hD hDpos.ne')
  have hax := (hcell i k).sub ((hpr.mul (hv i)).mul (hv k))
  have hden := (c.volumeDensity_contDiffAt data (hu hx)).of_le (m := 1) (by simp)
  have he : ContDiffAt ℝ 1 (fun y => Real.exp (2*t y)) x :=
    Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul ht)
  exact ⟨hax,hden.mul ((he.mul hl).mul (hD.sqrt hDpos.ne')),hR⟩

theorem chart_height_principal_regular (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (x : SpatialPoint) (hx : x ∈ U) (i k : SpatialIndex) :
    ContDiffAt ℝ 1 (fun y => chartHeightPrincipal c data scale hs Z f y i k) x := by
  obtain ⟨hA,hw,hR⟩ := chart_height_coefficients_regular c data scale hs ho hu f Z hZ hf x hx i k
  exact (hw.mul hR).mul hA

theorem chart_height_principal_at_join (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ)
    (x : SpatialPoint) (hx : x ∈ c.chart.target) (hg : c.metricInCoordinates data x = 1)
    (ha : ∀ i ≠ (0 : SpatialIndex), partialDerivative i f x = 0) :
    ∃ lam > (0:ℝ), ∀ v : CartesianPoint, lam * (∑ i, (v i)^2) ≤
      ∑ i, ∑ k, chartHeightPrincipal c data scale hs Z f x i k * v i * v k := by
  let j := joinChartJet (c.metricInCoordinates data) f Z x
  let t := height 1 scale hs j
  let D := denominator 1 scale hs j
  let R := response 1 scale hs j
  let w := c.volumeDensity data x * R / 4
  have hw : 0 < w := div_pos (mul_pos (c.volumeDensity_pos data hx) (response_pos 1 scale hs j)) (by norm_num)
  obtain ⟨b,hb,_,_,h⟩ := uniform_principal_of_height_floor_and_ceiling scale t j.1 hs
  have hq := normalized_chart_slope c data f Z x hg
  have ht : c.profileHeightInChart data scale hs Z f x = t := by unfold t profileHeightInChart height; rw [hq]; rfl
  have hgrad (i : SpatialIndex) : jetGradient (c.metricInCoordinates data) x (fderiv ℝ f x) i = j.2.2.1 i := by
    simp [jetGradient,hg,Matrix.one_apply,j,joinChartJet,partialDerivative]
  have hsq : (fluxWeight 1 scale hs j)^2 = (profileLapse scale t)^2 / D := by
    rw [fluxWeight,div_pow,Real.sq_sqrt (denominator_pos _ _ _ _).le]
  have heq (i k : SpatialIndex) : chartHeightPrincipal c data scale hs Z f x i k =
      w * weightedTensor 1 1 scale hs j i k := by
    unfold chartHeightPrincipal chartHeightAxial chartFluxWeight weightedTensor correction
    simp only [hg,inv_one,ht,hq,hgrad,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    rw [hsq]
    change _ = w * (4*conformalWeight 1 scale hs j * _)
    dsimp only [w,R,t,D,conformalWeight,response,denominator,j] at *
    ring
  refine ⟨w*b,mul_pos hw hb,?_⟩
  intro v
  have hv := (h j le_rfl le_rfl ha v).1
  have hn : axialPair 1 v v = ∑ i, (v i)^2 := by simp [axialPair,Fin.sum_univ_three]; ring
  rw [hn] at hv
  calc
    _ = w*(b*(∑ i, (v i)^2)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hw.le
    _ = _ := by simp only [tensorPairing,heq,Finset.mul_sum,mul_assoc]

/-- A closed-floor solution of the original scalar weak balance and the
tensor-free first trace equation has strictly larger height at the reflected
join. All estimates, the local operator and the weak height equation are
constructed in this theorem. -/
theorem strict_join_height_of_scalar_equations [T2Space M]
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hint : ∀ z ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint z)
    (scale τ δ ε size s : ℝ) (hs : 0 < scale) (hτ : 0 ≤ τ) (hδ : δ ≤ 1) (hpath : s < 4)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z bulk : SpatialPoint → ℝ) (hf : ContDiffOn ℝ 2 f U) (hZ : ContDiffOn ℝ 1 Z U)
    (hbulk : ContinuousOn bulk U) (x : SpatialPoint) (hx : x ∈ U) (hjoin : x 0 = 0)
    (hg : c.metricInCoordinates data x = 1) (hp : ProductCollarAt (c.metricInCoordinates data) x)
    (hodd : (fun y => f (NeumannReflection.reflection 0 y)) =ᶠ[𝓝 x] (fun y => -f y))
    (hfirst : TensorFreeTraceNear c data scale hs τ Z f x)
    (ρ P₀ P₁ : ℝ) (penalty : ℝ → ℝ) (hpen : penalty 0 = 1) :
    let j := joinChartJet (c.metricInCoordinates data) f Z x
    let t := c.profileHeightInChart data scale hs Z f
    (∀ y ∈ U, -ε ≤ t y) →
    ρ < size * (P₀ + (1-(denominator 1 scale hs j)⁻¹)*P₁) →
    bulk x = c.volumeDensity data x * scalarLoad 1 0 scale hs s δ τ ε size ρ P₀ P₁ penalty j →
    (∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ U →
      (∑ i, ∫ y in U, chartScalarFlux c data scale hs Z f i y * partialDerivative i test y) =
      ∫ y in U, -bulk y * test y) →
    -ε < t x := by
  intro j t hfloor hcharge hb hweak
  let A := chartHeightPrincipal c data scale hs Z f
  have hj := joinChartJet_of_local_odd_product (c.metricInCoordinates data) f Z ho x hx hjoin hg hp hf hodd
  obtain ⟨lam,hlam,hell⟩ := chart_height_principal_at_join c data scale hs f Z x (hu hx) hg (oddJoin_jet_components _ hj).1
  obtain ⟨L,hL,hb₀,hc₀,heq⟩ := local_height_operator_of_coercive_matrix A x
    (chart_height_principal_regular c data scale hs ho hu f Z hZ hf x hx) lam hlam hell
  have hloc : ∀ᶠ y in 𝓝 x, TensorFreeTraceNear c data scale hs τ Z f y := hfirst.eventually_nhds
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ U ∧ TensorFreeTraceNear c data scale hs τ Z f y ∧ ∀ i k, L.a y i k = A y i k :=
    Filter.Eventually.and (ho.mem_nhds hx) (hloc.and heq)
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hnear
  let V := ball x r
  have hxV : x ∈ V := mem_ball_self hr
  have hVU : V ⊆ U := fun y hy => (hrU hy).1
  have hTV : ∀ y ∈ V, TensorFreeTraceNear c data scale hs τ Z f y := fun y hy => (hrU hy).2.1
  apply strict_height_at_reflected_join c data scale τ δ ε size s hs hτ hδ hpath isOpen_ball
    (hVU.trans hu) f Z (hZ.mono hVU) (hf.mono hVU) x hxV hjoin hg hp hodd hfirst ρ P₀ P₁ penalty hpen bulk
    (fun y hy => hfloor y (hVU hy)) hcharge hb
  · exact ((join_divergence_continuousOn c data scale τ hs isOpen_ball (hVU.trans hu)
      f Z (hZ.mono hVU) (hf.mono hVU) hTV).sub (hbulk.mono hVU)).continuousAt (isOpen_ball.mem_nhds hxV)
  · intro r' _ hr'
    refine ⟨L,hL,hc₀,?_⟩
    apply weak_height_from_join_scalar_balance c data hint scale τ hs isOpen_ball (hVU.trans hu)
      f Z bulk (hZ.mono hVU) (hf.mono hVU) (hbulk.mono hVU) hTV hr' L hL hb₀ hc₀
      (fun y hy => (hrU (hr' hy)).2.2)
    intro test htest hc hts
    let D := ball x r'
    have hDU : D ⊆ U := (ball_subset_closedBall.trans hr').trans hVU
    have hglobal := hweak test htest hc (hts.trans hDU)
    have hgrad (i : SpatialIndex) : (∫ y in U, chartScalarFlux c data scale hs Z f i y * partialDerivative i test y) =
        ∫ y in D, chartScalarFlux c data scale hs Z f i y * partialDerivative i test y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet hDU
      intro y hy
      have hout : y ∉ tsupport test := fun h => hy.2 (hts h)
      simp [partialDerivative, fderiv_of_notMem_tsupport ℝ hout]
    have hsource : (∫ y in U, -bulk y * test y) = ∫ y in D, -bulk y * test y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet hDU
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy.2 (hts h)),mul_zero]
    simpa only [hgrad,hsource] using hglobal

end JSPPenrose.FixedProfileJet
