module

public import ProfileEstimates.InteriorHeightComparison
public import JSPPenrose.ConstantTraceInitialData
public import JSPPenrose.IntrinsicH1CoordinatePartials

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Bundle Filter Manifold Matrix Set SmoothCoordinateChart CoupledWarp
open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- Intrinsic trace in the first-profile equation, expanded in the metric,
second fundamental form, gradient and Hessian. The multiplier scales the
prepared tensor; it is spatially constant. At multiplier one the expression
recovers the original intrinsic trace by simplifying multiplication by one. -/
def intrinsicFirstTrace (data : SmoothInitialData M) (F Z : M → ℝ) (a scale : ℝ)
    (hs : 0 < scale) (p : M) : ℝ :=
  let v := data.gradient F p
  let q := data.metric.inner p v v
  let t := profileHeight scale hs (Z p,Real.sqrt q)
  let b := normSquareFluxWeight (profileLapse scale) t q
  let factor := ((profileSlope scale t+4)/normSquareResponse (profileLapse scale) t q)*b^2
  a*data.intrinsicTrace data.secondFundamentalForm p + b*data.laplacian F p -
    factor*(a*data.secondFundamentalForm p v v + b*data.hessianTensor F p v v)

private theorem original_tensor_contractions (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F : M → ℝ) {x : SpatialPoint} (hx : x ∈ c.chart.target)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (c.chart.symm x)) (T : IntrinsicTensorField M) :
    let G := (c.metricInCoordinates data x)⁻¹
    let v := coordinateGradient (c.metricInCoordinates data) (F ∘ c.chart.symm) x
    let C := c.tensorComponents T x
    data.intrinsicTrace T (c.chart.symm x) = tensorTrace G C ∧
      T (c.chart.symm x) (data.gradient F (c.chart.symm x)) (data.gradient F (c.chart.symm x)) =
        tensorPairing C v v := by
  intro G v C
  refine ⟨c.intrinsicTrace_eq_coordinates data T hx,?_⟩
  rw [c.gradient_eq_coordinates_at data F hx hf]
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,
    smul_eq_mul,Finset.mul_sum,tensorPairing,v,C,tensorComponents,c.coordinateVector_in_chart _ hx]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- In every smooth chart the finite trace used in the height estimates
equals the intrinsic trace evaluated on the original fields. -/
theorem finite_trace_eq_intrinsic_first_trace (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (a scale : ℝ) (hs : 0 < scale) (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (c.chart.symm x)) :
    traceValue ((c.metricInCoordinates data x)⁻¹) (a • c.tensorInCoordinates data x) scale hs
        (chartFirstJet c data F Z x) = intrinsicFirstTrace data F Z a scale hs (c.chart.symm x) := by
  let y := c.chart.symm x
  let g := c.metricInCoordinates data
  let G := (g x)⁻¹
  let f := F ∘ c.chart.symm
  let j := chartFirstJet c data F Z x
  let B := coordinateHessian g f x
  let K := c.tensorInCoordinates data x
  let V := data.gradient F y
  let q := data.metric.inner y V V
  have hdiff := hF.mdifferentiableAt (by norm_num)
  have hfi : ContDiffAt ℝ 2 f x := by
    apply ContMDiffAt.contDiffAt
    exact hF.comp x ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hx)).of_le (by norm_num))
  have hq : slopeNormSq G j = q := by
    rw [show j = joinChartJet g f (Z ∘ c.chart.symm) x from chart_first_jet_eq_local_jet c data F Z x hfi]
    change slopeNormSq ((c.metricInCoordinates data x)⁻¹) _ = _
    rw [← chart_slope_eq_coordinate_jet c data f (Z ∘ c.chart.symm) x hx,
      c.profileSlopeSquareInChart_eq_tangentNorm_sq data F hx hdiff]
    exact data.tangentNorm_sq y V
  have ht : height G scale hs j = profileHeight scale hs (Z y,Real.sqrt q) := by
    unfold height
    rw [hq]
    rfl
  have hb : fluxWeight G scale hs j = normSquareFluxWeight (profileLapse scale) (height G scale hs j) q := by
    unfold fluxWeight denominator normSquareFluxWeight
    rw [hq]
  have hr : response G scale hs j = normSquareResponse (profileLapse scale) (height G scale hs j) q := by
    unfold response
    rw [hq]
  have hvec : gradient G j = coordinateGradient g f x := rfl
  have hH : c.tensorComponents (data.hessianTensor F) x = B := by
    ext i k
    change data.hessianTensor F y _ _ = B i k
    rw [← c.coordinateVector_in_chart i hx,← c.coordinateVector_in_chart k hx]
    exact c.hessianTensor_eq_coordinates_of_contMDiffAt_two data F i k hx hF
  obtain ⟨htrK,hvK⟩ := original_tensor_contractions c data F hx hdiff data.secondFundamentalForm
  obtain ⟨htrH,hvH⟩ := original_tensor_contractions c data F hx hdiff (data.hessianTensor F)
  change data.intrinsicTrace data.secondFundamentalForm y = tensorTrace G K at htrK
  change data.secondFundamentalForm y V V = tensorPairing K (coordinateGradient g f x) (coordinateGradient g f x) at hvK
  rw [hH] at htrH hvH
  change data.laplacian F y = tensorTrace G B at htrH
  change data.hessianTensor F y V V = tensorPairing B (coordinateGradient g f x) (coordinateGradient g f x) at hvH
  change traceValue G (a • K) scale hs j = a*data.intrinsicTrace data.secondFundamentalForm y +
    normSquareFluxWeight (profileLapse scale) _ q*data.laplacian F y - _*(a*data.secondFundamentalForm y V V +
    normSquareFluxWeight (profileLapse scale) _ q *data.hessianTensor F y V V)
  rw [htrK,htrH,hvK,hvH,← ht,← hb,← hr]
  unfold traceValue
  rw [hvec]
  have hjB : j.2.2.2 = B := rfl
  simp only [sumTensor,hjB,correction,tensorTrace,tensorPairing,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_add_distrib,mul_add]
  simp only [Fin.sum_univ_three]
  ring

/-- The C² representative and the intrinsic equation on the open carrier
supply the classical truncation hypothesis simultaneously on every chart. -/
theorem solves_first_trace_of_intrinsic_equation (D : Set M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (a scale τ : ℝ) (hs : 0 < scale)
    (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F D)
    (htrace : EqOn (intrinsicFirstTrace data F Z a scale hs) (fun p => τ*F p) (interior D)) :
    SolvesFirstTrace D data F Z a scale τ hs := by
  intro c x hx hreg
  have hf := (hF _ (interior_subset hreg.1)).contMDiffAt (mem_interior_iff_mem_nhds.mp hreg.1)
  refine ⟨?_,(finite_trace_eq_intrinsic_first_trace c data F Z a scale hs x hx hf).trans (htrace hreg.1)⟩
  exact (hf.comp x ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hx)).of_le (by norm_num))).contDiffAt

/-- The canonical affine homotopy prepares the tensor as `a K` and
keeps the metric fixed. Its intrinsic first trace has exactly the multiplier
used by the chart estimate on the original data. -/
theorem intrinsic_first_trace_affine_zero (data : SmoothInitialData M) (F Z : M → ℝ)
    (a scale : ℝ) (hs : 0 < scale) (p : M) :
    intrinsicFirstTrace (data.affineSecondFundamental a 0) F Z 1 scale hs p =
      intrinsicFirstTrace data F Z a scale hs p := by
  simp only [intrinsicFirstTrace, one_mul, SmoothInitialData.affineSecondFundamental_trace,
    SmoothInitialData.affineSecondFundamental_apply, mul_zero, zero_mul, add_zero]
  rfl

/-- The first-equation output for the prepared data supplies every original
chart equation with capillarity and the homotopy multiplier unchanged. -/
theorem solves_first_trace_of_prepared_intrinsic_equation (D : Set M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (a scale τ : ℝ) (hs : 0 < scale)
    (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F D)
    (htrace : EqOn (intrinsicFirstTrace (data.affineSecondFundamental a 0) F Z 1 scale hs)
      (fun p => τ*F p) (interior D)) :
    SolvesFirstTrace D data F Z a scale τ hs := by
  apply solves_first_trace_of_intrinsic_equation D data F Z a scale τ hs hF
  intro p hp
  exact (intrinsic_first_trace_affine_zero data F Z a scale hs p).symm.trans (htrace hp)

open MeasureTheory EllipticPdes.Sobolev EllipticPdes.Embedding
open scoped RealInnerProductSpace

/-- Raising both indices of the actual covariant weighted principal in an
arbitrary chart gives the trace principal with the scalar factor four. -/
theorem raised_weighted_principal (g : CovariantTensor) (hg : g.PosDef) (scale : ℝ)
    (hs : 0 < scale) (j : Input) (i k : SpatialIndex) :
    tensorPairing (weightedTensor g g⁻¹ scale hs j) (fun r => g⁻¹ r i) (fun r => g⁻¹ r k) =
      (4 * conformalWeight g⁻¹ scale hs j) * tracePrincipal g⁻¹ scale hs j i k := by
  let G := g⁻¹
  have hsym (r t : SpatialIndex) : G r t = G t r := by
    simpa only [star_trivial] using hg.inv.isHermitian.apply t r
  have hm : tensorPairing g (fun r => G r i) (fun r => G r k) = G i k := by
    calc
      _ = ∑ r, G r i * (g * G) r k := by
        simp only [tensorPairing, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
      _ = G k i := by
        rw [show g * G = 1 from Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne')]
        simp [Matrix.one_apply]
      _ = G i k := hsym _ _
  let d := j.2.2.1
  have hv : tensorPairing (vecMulVec d d) (fun r => G r i) (fun r => G r k) =
      gradient G j i * gradient G j k := by
    simp only [tensorPairing,Matrix.vecMulVec_apply,gradient,Matrix.mulVec,dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro t _
    rw [hsym r i,hsym t k]
    dsimp only [d]
    ring
  let u := 4 * conformalWeight G scale hs j
  let p := correction G scale hs j
  have hlin : tensorPairing (u • (g - p • vecMulVec d d)) (fun r => G r i) (fun r => G r k) =
      u*(tensorPairing g (fun r => G r i) (fun r => G r k) -
        p*tensorPairing (vecMulVec d d) (fun r => G r i) (fun r => G r k)) := by
    simp only [tensorPairing,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
      Fin.sum_univ_three]
    ring
  rw [hm,hv] at hlin
  exact hlin

/-- The finite-jet versions of the localized principal matrix and drift
give the precise flux paired against each coordinate test derivative. -/
theorem canonical_flux_eq_weighted_components (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0 < scale) (f z : SpatialPoint → ℝ) (K : TensorField)
    (x : SpatialPoint) (hx : x ∈ c.chart.target) (k : SpatialIndex) :
    let g := c.metricInCoordinates data x
    let G := g⁻¹
    let j := joinChartJet (c.metricInCoordinates data) f z x
    let d := c.volumeDensity data x
    canonicalCoordinateFlux c data scale s hs f z K k x =
      (∑ i, (d * tensorPairing (weightedTensor g G scale hs j) (fun r => G r i) (fun r => G r k)) *
        partialD i z x) + d * vectorLoad G (K x) scale hs s j k := by
  intro g G j d
  have hpair (i : SpatialIndex) :
      tensorPairing (weightedTensor g G scale hs j) (fun r => G r i) (fun r => G r k) =
        (4 * conformalWeight G scale hs j) * tracePrincipal G scale hs j i k :=
    raised_weighted_principal g (c.metricInCoordinates_posDef data hx) scale hs j i k
  change d*(conformalWeight G scale hs j * (∑ i, tracePrincipal G scale hs j i k * (4 * partialD i z x)) +
    vectorLoad G (K x) scale hs s j k) = _
  simp_rw [hpair]
  rw [mul_add]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem integrable_test_partial {U : Set SpatialPoint} {v test : SpatialPoint → ℝ}
    (hv : ContinuousOn v U) (ht : IsTestFn U test) (k : SpatialIndex) :
    IntegrableOn (fun x => v x * partialD k test x) U := by
  have hs : tsupport (partialD k test) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (spatialDirection k)).trans ht.2.2
  have hc : HasCompactSupport (partialD k test) := ht.2.1.fderiv_apply ℝ (spatialDirection k)
  have hd : Continuous (partialD k test) :=
    (ht.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hlocal : IntegrableOn (fun x => v x * partialD k test x) (tsupport (partialD k test)) volume :=
    ((hv.mono hs).mul hd.continuousOn).integrableOn_compact hc
  apply Integrable.integrableOn
  apply hlocal.integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- The localized generator equation uses the energy solution's weak
partials. Equality of its value class with the actual C¹ representative
identifies every derivative under the integral, including the drift. -/
theorem canonical_balance_of_local_graph_equation (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s δ τ ε size : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U)
    (f z : SpatialPoint → ℝ) (K : TensorField) (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ)
    (graph : H1amb U) (hgraph : graph ∈ W12 U) (hz : ContDiffOn ℝ 1 z U)
    (hvalue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict U] z)
    (A : TensorField) (B : SpatialPoint → SpatialPoint) (bulk : SpatialPoint → ℝ)
    (hA : ∀ i k, ContinuousOn (fun x => A x i k) U)
    (hB : ∀ k, ContinuousOn (fun x => B x k) U)
    (hflux : ∀ x ∈ U, ∀ k, canonicalCoordinateFlux c data scale s hs f z K k x =
      (∑ i, A x i k * partialD i z x) + B x k)
    (hbulk : EqOn (canonicalCoordinateBulk c data scale s δ τ ε size hs f z K ρ P₀ P₁ penalty) bulk U)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn U test →
      (∑ i : SpatialIndex, ∑ k : SpatialIndex, ∫ x in U,
        A x i k * graph i.succ x * partialD k test x) +
      (∫ x in U, inner ℝ (B x) (_root_.gradient test x)) = -(∫ x in U, bulk x * test x)) :
    CanonicalWeakBalanceOn c data scale s δ τ ε size hs U f z K ρ P₀ P₁ penalty := by
  intro test ht hc hsup
  have htest : IsTestFn U test := ⟨ht,hc,hsup⟩
  have hpart := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 ho graph hgraph z hz hvalue
  have hz' (i : SpatialIndex) : ContinuousOn (partialD i z) U := by
    intro x hx
    exact ((((hz x hx).contDiffAt (ho.mem_nhds hx)).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hterm (i k : SpatialIndex) : IntegrableOn (fun x => (A x i k * partialD i z x) * partialD k test x) U :=
    integrable_test_partial ((hA i k).mul (hz' i)) htest k
  have hdrift (k : SpatialIndex) : IntegrableOn (fun x => B x k * partialD k test x) U :=
    integrable_test_partial (hB k) htest k
  have hcolumn (k : SpatialIndex) :
      (∫ x in U, canonicalCoordinateFlux c data scale s hs f z K k x * partialDerivative k test x) =
        (∑ i, ∫ x in U, A x i k * graph i.succ x * partialD k test x) +
          ∫ x in U, B x k * partialD k test x := by
    calc
      _ = ∫ x in U, (∑ i : SpatialIndex, (A x i k * partialD i z x) * partialD k test x) +
          B x k * partialD k test x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
        rw [hflux x hx k,add_mul,Finset.sum_mul]
        rfl
      _ = (∑ i, ∫ x in U, A x i k * partialD i z x * partialD k test x) +
          ∫ x in U, B x k * partialD k test x := by
        rw [integral_add (integrable_finsetSum _ fun i _ => hterm i k) (hdrift k),
          integral_finsetSum _ (fun i _ => hterm i k)]
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        filter_upwards [hpart i] with x hx
        rw [hx]
  have hinner : (∑ k, ∫ x in U, B x k * partialD k test x) = ∫ x in U, inner ℝ (B x) (_root_.gradient test x) := by
    rw [← integral_finsetSum _ (fun k _ => hdrift k)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply, partialD, partialDerivative,spatialDirection]
  calc
    _ = -(∫ x in U, bulk x * test x) := by
      simp_rw [hcolumn]
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), hinner]
      exact hequation test htest
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      rw [hbulk hx,neg_mul]

end JSPPenrose.FixedProfileJet
