module

public import ProfileEstimates.ProductJoinChart
public import FacePenrose.PhysicalFloorComparison

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Filter Set Matrix SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Manifold MeasureTheory Metric
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Unweighted projected Hessian trace in the actual coordinate flux decomposition. -/
def chartProjectedTrace (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (x : SpatialPoint) : ℝ :=
  let g := c.metricInCoordinates data
  let v := jetGradient g x (fderiv ℝ f x)
  let H := jetHessian g x (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x)
  let t := c.profileHeightInChart data scale hs Z f x
  let q := c.profileSlopeSquareInChart data f x
  let l := profileLapse scale t
  let projection := (profileSlope scale t + 4) / normSquareResponse (profileLapse scale) t q * (l^2 / (1+l^2*q))
  JSPPenrose.tensorTrace g (fun _ => H) x - projection * ∑ i, ∑ k, v i * v k * H i k

/-- The first scalar equation on a tensor-free germ, before any derivatives
of that equation are taken. -/
def TensorFreeTraceNear (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (τ : ℝ) (Z f : SpatialPoint → ℝ) (x : SpatialPoint) : Prop :=
  ∀ᶠ y in 𝓝 x, let l := profileLapse scale (c.profileHeightInChart data scale hs Z f y)
    l / Real.sqrt (1+l^2*c.profileSlopeSquareInChart data f y) *
      chartProjectedTrace c data scale hs Z f y = τ * f y

def chartTraceFlux (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (i : SpatialIndex) (y : SpatialPoint) : ℝ :=
  c.volumeDensity data y * c.profileBochnerWeightInChart data scale hs Z f y *
    chartProjectedTrace c data scale hs Z f y * jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) i

/-- The remaining flux is the trace flux on a tensor-free neighborhood. -/
def joinDivergenceDensity (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (x : SpatialPoint) : ℝ :=
  let W := c.profileBochnerWeightInChart data scale hs Z f
  W x * c.bochnerDivergenceDensity data f x +
    (∑ i, c.bochnerFluxDensity data f i x * partialDerivative i W x) +
    ∑ i, partialDerivative i (chartTraceFlux c data scale hs Z f i) x

theorem chart_trace_flux_divergence_at_zero (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1) (hz : f x = 0)
    (hfirst : TensorFreeTraceNear c data scale hs τ Z f x) :
    let j := joinChartJet (c.metricInCoordinates data) f Z x
    (∑ i, partialDerivative i (chartTraceFlux c data scale hs Z f i) x) =
      c.volumeDensity data x * conformalWeight 1 scale hs j *
        (τ * profileCapillarySlope scale (height 1 scale hs j) (slopeNormSq 1 j)) := by
  intro j
  let t := c.profileHeightInChart data scale hs Z f
  let g := c.metricInCoordinates data
  let v := fun y => jetGradient g y (fderiv ℝ f y)
  let D := fun y => 1+(profileLapse scale (t y))^2*c.profileSlopeSquareInChart data f y
  have hfx := hf.contDiffAt (ho.mem_nhds hx)
  have htx := ((c.profileHeightInChart_contDiffOn data scale hs ho hu hZ hf).contDiffAt
    (ho.mem_nhds hx)).differentiableAt_one
  have hlx := ((profileLapse_contDiff scale).differentiable (by norm_num) (t x)).comp x htx
  have hdens := (c.volumeDensity_contDiffAt data (hu hx)).differentiableAt (by simp)
  have hinv := (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (hu hx))
    (c.metricInCoordinates_posDef data (hu hx)).det_pos.ne').differentiableAt (by simp)
  have hfd := hfx.fderiv_right (m := 1) (by norm_num)
  have hgrad (i : SpatialIndex) : DifferentiableAt ℝ (fun y => v y i) x := by
    apply DifferentiableAt.fun_sum
    intro k _
    have hcell : DifferentiableAt ℝ (fun y => (g y)⁻¹ i k) x :=
      ((differentiableAt_pi.mp (differentiableAt_pi.mp hinv i)) k)
    exact hcell.mul (hfd.differentiableAt_one.clm_apply (differentiableAt_const _))
  have hA (i : SpatialIndex) : DifferentiableAt ℝ (fun y => c.volumeDensity data y * Real.exp (2*t y) *
      (profileLapse scale (t y))^2 * τ * v y i) x :=
    ((((hdens.mul ((htx.const_mul 2).exp)).mul (hlx.pow 2)).mul_const τ).mul (hgrad i))
  have h := trace_flux_divergence_at_join x f t (c.volumeDensity data) (chartProjectedTrace c data scale hs Z f)
    v D scale τ (hfx.differentiableAt (by norm_num)) hz hA hfirst
  change (∑ i, partialDerivative i (chartTraceFlux c data scale hs Z f i) x) = _ at h
  rw [h]
  have hn := normalized_chart_slope c data f Z x hg
  have htime : t x = height 1 scale hs j := by unfold t profileHeightInChart height; rw [hn]; rfl
  have hv (i : SpatialIndex) : v x i = partialDerivative i f x := by
    simp [v,jetGradient,g,hg,Matrix.one_apply,partialDerivative]
  have hnorm : (∑ i, partialDerivative i f x * v x i) = slopeNormSq 1 j := by
    simp only [hv,slopeNormSq,Matrix.one_mulVec]
    change (∑ i, _ * _) = max 0 (∑ i, partialDerivative i f x * partialDerivative i f x)
    rw [max_eq_right (Finset.sum_nonneg (fun i _ => mul_self_nonneg _))]
  rw [hnorm,htime]
  unfold conformalWeight profileCapillarySlope profileRootDenominator
  change _ = _ * (Real.exp _ * _ * Real.sqrt (denominator 1 scale hs j)) *
    (τ * (_ * _ / Real.sqrt (denominator 1 scale hs j)))
  field_simp [(Real.sqrt_pos.mpr (denominator_pos 1 scale hs j)).ne']

/-- At a contact with the closed floor the whole source of the weak height
equation is strictly positive on the reflected tensor-free collar. The
calculation uses the first trace equation itself and the pointwise penalty margin. -/
theorem reflected_join_source_positive (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ δ ε size s : ℝ) (hs : 0 < scale) (hτ : 0 ≤ τ) (hδ : δ ≤ 1) (hpath : s < 4)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target) (f Z : SpatialPoint → ℝ)
    (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (x : SpatialPoint) (hx : x ∈ U) (hjoin : x 0 = 0) (hg : c.metricInCoordinates data x = 1)
    (hp : ProductCollarAt (c.metricInCoordinates data) x)
    (hodd : (fun y => f (NeumannReflection.reflection 0 y)) =ᶠ[𝓝 x] (fun y => -f y))
    (hfirst : TensorFreeTraceNear c data scale hs τ Z f x)
    (ρ P₀ P₁ : ℝ) (penalty : ℝ → ℝ) (hpen : penalty 0 = 1) :
    let j := joinChartJet (c.metricInCoordinates data) f Z x
    let t := c.profileHeightInChart data scale hs Z f
    (∀ y ∈ U, -ε ≤ t y) → t x = -ε →
    ρ < size * (P₀ + (1-(denominator 1 scale hs j)⁻¹)*P₁) →
    0 < joinDivergenceDensity c data scale hs Z f x - c.volumeDensity data x *
      scalarLoad 1 0 scale hs s δ τ ε size ρ P₀ P₁ penalty j := by
  intro j t hlow hcontact hcharge
  have hmin : IsLocalMin t x := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact hcontact.le.trans (hlow y hy)
  have hcrit := hmin.fderiv_eq_zero
  have hq := normalized_chart_slope c data f Z x hg
  have ht : t x = height 1 scale hs j := by unfold t profileHeightInChart height; rw [hq]; rfl
  have hz : f x = 0 := by
    have hfix : NeumannReflection.reflection 0 x = x := by
      ext i
      rw [NeumannReflection.reflection_apply]
      by_cases hi : i = 0
      · subst i; simp [hjoin]
      · simp [NeumannReflection.reflectionSign, hi]
    have h := hodd.self_of_nhds
    change f (NeumannReflection.reflection 0 x) = -f x at h
    rw [hfix] at h
    linarith
  have hj := joinChartJet_of_local_odd_product (c.metricInCoordinates data) f Z ho x hx hjoin hg hp hf hodd
  have hsym (i k : SpatialIndex) : j.2.2.2 i k = j.2.2.2 k i := by
    change jetHessian _ _ _ _ i k = jetHessian _ _ _ _ k i
    unfold jetHessian
    rw [((hf.contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) :
      IsSymmSndFDerivAt ℝ f x).eq (spatialDirection i) (spatialDirection k)]
    simp_rw [c.coordinateChristoffel_symmetric data x _ i k]
  have hcov := normalized_chart_critical_covector c data scale hs ho hu f Z hZ hf x hx hg hcrit
  have hb := bochner_density_at_product_join c data scale hs ho hu f Z hZ hf x hx hg hp hcrit hj hsym
  have hr := chart_trace_flux_divergence_at_zero c data scale τ hs ho hu f Z hZ hf x hx hg hz hfirst
  have hlt := scalarLoad_lt_odd_join_critical_terms scale hs j hj hsym hcov s δ τ ε size ρ P₀ P₁ penalty hpen
    (ht.symm.trans hcontact) hpath hδ hτ hcharge
  unfold joinDivergenceDensity
  dsimp only at hb hr ⊢
  rw [hb,hr]
  exact sub_pos.mpr (by simpa only [mul_add,mul_assoc] using
    mul_lt_mul_of_pos_left hlt (c.volumeDensity_pos data (hu hx)))

/-- Strict height at a reflected join of the double from the local weak
height equation with its actual correction density. No contact-sign or
derivative-of-trace inequality is assumed. -/
theorem strict_height_at_reflected_join (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ δ ε size s : ℝ) (hs : 0 < scale) (hτ : 0 ≤ τ) (hδ : δ ≤ 1) (hpath : s < 4)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target) (f Z : SpatialPoint → ℝ)
    (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (x : SpatialPoint) (hx : x ∈ U) (hjoin : x 0 = 0) (hg : c.metricInCoordinates data x = 1)
    (hp : ProductCollarAt (c.metricInCoordinates data) x)
    (hodd : (fun y => f (NeumannReflection.reflection 0 y)) =ᶠ[𝓝 x] (fun y => -f y))
    (hfirst : TensorFreeTraceNear c data scale hs τ Z f x)
    (ρ P₀ P₁ : ℝ) (penalty : ℝ → ℝ) (hpen : penalty 0 = 1) (bulk : SpatialPoint → ℝ) :
    let j := joinChartJet (c.metricInCoordinates data) f Z x
    let t := c.profileHeightInChart data scale hs Z f
    let source := fun y => joinDivergenceDensity c data scale hs Z f y - bulk y
    (∀ y ∈ U, -ε ≤ t y) →
    ρ < size * (P₀ + (1-(denominator 1 scale hs j)⁻¹)*P₁) →
    bulk x = c.volumeDensity data x * scalarLoad 1 0 scale hs s δ τ ε size ρ P₀ P₁ penalty j →
    ContinuousAt source x →
    (∀ r > 0, closedBall x r ⊆ U → ∃ (L : FullEllipticOp 3) (_ : IsLipCoeff L.toEllipticCoeff),
      L.c = (fun _ => 0) ∧ ∃ (v : H1amb (ball x r)) (S : L2D (ball x r)),
      IsLocalWeakSolution L (ball x r) v S ∧
      (v 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball x r)] t ∧
      S =ᵐ[volume.restrict (ball x r)] source) → -ε < t x := by
  intro j t source hlow hcharge hbulk hcontinuity hweak
  by_contra h
  have hc := le_antisymm (le_of_not_gt h) (hlow x hx)
  have hpos : 0 < source x := by
    change 0 < _ - bulk x
    rw [hbulk]
    exact reflected_join_source_positive c data scale τ δ ε size s hs hτ hδ hpath ho hu f Z
      hZ hf x hx hjoin hg hp hodd hfirst ρ P₀ P₁ penalty hpen hlow hc hcharge
  exact h (strict_height_at_interior_of_positive_weak_source (ho.mem_nhds hx)
    (c.profileHeightInChart_contDiffOn data scale hs ho hu hZ hf).continuousOn
    hlow hcontinuity hpos hweak)

end JSPPenrose.FixedProfileJet
