module

public import ProfileEstimates.InteriorProfileFlux

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp Matrix Filter Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- At a stationary point the derivative of the raised gradient loses the
metric derivative and equals the covariant Hessian in a normalized chart. -/
theorem partial_raised_gradient_at_stationary_slope (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (f : SpatialPoint → ℝ) (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hf : ContDiffAt ℝ 2 f x) (hg : c.metricInCoordinates data x = 1) (hdf : fderiv ℝ f x = 0)
    (i k : SpatialIndex) :
    partialDerivative k (fun y => jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) i) x =
      jetHessian (c.metricInCoordinates data) x (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) i k := by
  let g := c.metricInCoordinates data
  have hi := (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data hx)
    (c.metricInCoordinates_posDef data hx).det_pos.ne').differentiableAt (by simp)
  have hcell (m : SpatialIndex) : DifferentiableAt ℝ (fun y => (g y)⁻¹ i m) x :=
    differentiableAt_pi.mp (differentiableAt_pi.mp hi i) m
  have hpart (m : SpatialIndex) : DifferentiableAt ℝ (fun y => fderiv ℝ f y (spatialDirection m)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt_one
  have hterm (m : SpatialIndex) := partialDerivative_mul (hcell m) (hpart m) k
  change partialDerivative k (fun y => ∑ m, (g y)⁻¹ i m * fderiv ℝ f y (spatialDirection m)) x = _
  rw [partialDerivative_sum Finset.univ (f := fun m y => (g y)⁻¹ i m * fderiv ℝ f y (spatialDirection m))
    (fun m _ => (hcell m).mul (hpart m)) k]
  simp only [hterm,hdf,_root_.zero_apply,mul_zero,zero_add]
  dsimp only [g]
  rw [hg,inv_one]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change partialDerivative k (partialDerivative i f) x = _
  rw [Elliptic.secondPartial_eq_fderiv_fderiv hf k i]
  unfold jetHessian
  simp only [_root_.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (spatialDirection k) (spatialDirection i)

private theorem raised_zero (g : TensorField) (x : SpatialPoint) (i : SpatialIndex) :
    jetGradient g x 0 i = 0 := by simp [jetGradient]

private theorem norm_scaled (l : ℝ) (H : CovariantTensor) :
    tensorNormSq 1 (l • H) = l^2 * tensorNormSq 1 H := by
  simp only [tensorNormSq_one, Matrix.smul_apply, smul_eq_mul, mul_pow,Finset.mul_sum]

/-- This is the full divergence of both correction fluxes. At zero slope
all curvature and coefficient derivatives drop out. The trace square cancels
between the Bochner and first-equation contributions. -/
theorem corrected_divergence_at_stationary_slope (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s τ a : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (hz : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (hK : ∀ y ∈ U, ∀ i k, ContDiffAt ℝ 1 (fun z => K z i k) y)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1) (hdf : fderiv ℝ f x = 0)
    (heq : ChartTraceEquation c data scale τ a hs Z f K x) :
    let j := joinChartJet (c.metricInCoordinates data) f Z x
    let H := fluxWeight 1 scale hs j • j.2.2.2
    correctedDivergenceDensity c data scale hs Z f (chartRegularFlux c data scale s τ a hs Z f K) x =
      c.volumeDensity data x * conformalWeight 1 scale hs j *
        (tensorNormSq 1 H + max (1-s) 0 * ∑ i, ∑ k, K x i k * H i k) := by
  intro j H
  let g := c.metricInCoordinates data
  let v := fun y i => jetGradient g y (fderiv ℝ f y) i
  let B := jetHessian g x (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x)
  let t := c.profileHeightInChart data scale hs Z f
  let l := profileLapse scale (t x)
  let w := chartTraceMultiplier c data scale hs Z f x
  let γ := max (1-s) 0
  have hfx := hf.contDiffAt (ho.mem_nhds hx)
  have hv := chart_raised_gradient_regular c data f x (hu hx) hfx
  have hv₀ (i : SpatialIndex) : v x i = 0 := by simp [v,hdf,raised_zero]
  have hdv := partial_raised_gradient_at_stationary_slope c data f x (hu hx) hfx hg hdf
  have hdfj : j.2.2.1 = 0 := by ext i; simp [j,joinChartJet,partialDerivative,hdf]
  have hqj : slopeNormSq 1 j = 0 := by simp [slopeNormSq,hdfj]
  have hq : c.profileSlopeSquareInChart data f x = 0 := (normalized_chart_slope c data f Z x hg).trans hqj
  have ht : t x = height 1 scale hs j := by unfold t profileHeightInChart height; rw [hq,hqj]; rfl
  have hD : denominator 1 scale hs j = 1 := by simp [denominator,hqj]
  have hb : fluxWeight 1 scale hs j = l := by simp [fluxWeight,hD,l,ht]
  have hA (m k : SpatialIndex) : chartHeightAxial c data scale hs Z f x m k = (1 : CovariantTensor) m k := by
    simp [chartHeightAxial,hdf,raised_zero,hg]
  have hB : JSPPenrose.tensorTrace g (fun _ => B) x = tensorTrace 1 B := by
    simp [JSPPenrose.tensorTrace,tensorTrace,g,hg]
  have hproj : chartProjectedTrace c data scale hs Z f x = tensorTrace 1 B := by
    unfold chartProjectedTrace
    dsimp only
    change JSPPenrose.tensorTrace g (fun _ => B) x - _ * ∑ i, ∑ k, v x i * v x k * B i k = _
    simp [hv₀,hB]
  have hforce : τ*f x - a*chartTensorTrace c data scale hs Z f K x = l * tensorTrace 1 B := by
    simpa only [ChartTraceEquation,hq,mul_zero,add_zero,Real.sqrt_one,div_one,hproj,l,t] using heq.symm
  have hmat (i k : SpatialIndex) : chartDriftMatrix c data scale s hs Z f K x i k = w*γ*K x i k := by
    simp [chartDriftMatrix,w,γ,hA,Matrix.one_apply]
  obtain ⟨hT,hM⟩ := chart_correction_coefficients_regular c data scale s τ a hs ho hu f Z K hz hf hK x hx
  have hregular (k : SpatialIndex) : partialDerivative k (chartRegularFlux c data scale s τ a hs Z f K k) x =
      w*(l*tensorTrace 1 B)* B k k + ∑ i, (w*γ*K x i k)*B i k := by
    let T := fun y => chartTraceMultiplier c data scale hs Z f y * (τ*f y-a*chartTensorTrace c data scale hs Z f K y)
    let D := chartDriftMatrix c data scale s hs Z f K
    have htD : DifferentiableAt ℝ T x := hT.differentiableAt_one
    have hvD (i : SpatialIndex) : DifferentiableAt ℝ (fun y => v y i) x := (hv i).differentiableAt_one
    have hmD (i : SpatialIndex) : DifferentiableAt ℝ (fun y => D y i k) x := (hM i k).differentiableAt_one
    have hsum : DifferentiableAt ℝ (fun y => ∑ i, D y i k * v y i) x :=
      DifferentiableAt.fun_sum fun i _ => (hmD i).mul (hvD i)
    have hp (i : SpatialIndex) := partialDerivative_mul (hmD i) (hvD i) k
    change partialDerivative k (fun y => T y * v y k + ∑ i, D y i k * v y i) x = _
    have hadd : partialDerivative k (fun y => T y * v y k + ∑ i, D y i k * v y i) x =
        partialDerivative k (fun y => T y * v y k) x + partialDerivative k (fun y => ∑ i, D y i k * v y i) x := by
      unfold partialDerivative
      rw [fderiv_fun_add (f := fun y => T y * v y k) (htD.mul (hvD k)) hsum]
      rfl
    rw [hadd,partialDerivative_mul htD (hvD k) k,partialDerivative_sum Finset.univ
      (f := fun i y => D y i k * v y i) (fun i _ => (hmD i).mul (hvD i)) k]
    have hdv' (i : SpatialIndex) : partialDerivative k (fun y => v y i) x = B i k := hdv i k
    simp only [hp,hv₀,mul_zero,zero_add,hdv',T,hforce,D,hmat]
    rfl
  have hdiv : c.bochnerDivergenceDensity data f x =
      c.volumeDensity data x * (tensorNormSq 1 B - (tensorTrace 1 B)^2) := by
    have hn : JSPPenrose.tensorNormSq g (fun _ => B) x = tensorNormSq 1 B := by
      simp [JSPPenrose.tensorNormSq,tensorNormSq,g,hg]
    unfold bochnerDivergenceDensity bochnerDivergence
    change _ * (JSPPenrose.tensorNormSq g (fun _ => B) x - (JSPPenrose.tensorTrace g (fun _ => B) x)^2 +
      ∑ i, ∑ k, v x i * v x k * coordinateRicci g x i k) = _
    simp [hn,hB,hv₀]
  have hzero (i : SpatialIndex) : c.bochnerFluxDensity data f i x = 0 := by
    simp [bochnerFluxDensity,bochnerFluxComponent,hdf,raised_zero]
  have hsum : (∑ k, ∑ i, w*γ*K x i k*B i k) = w*γ*(∑ i, ∑ k, K x i k*B i k) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum,mul_assoc]
  have hsumH : (∑ i, ∑ k, K x i k * H i k) = l*(∑ i, ∑ k, K x i k*B i k) := by
    change (∑ i, ∑ k, K x i k * ((fluxWeight 1 scale hs j • B) i k)) = _
    simp only [hb,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      change K x i k * (l * B i k) = l * (K x i k * B i k)
      ring
  have hW : c.profileBochnerWeightInChart data scale hs Z f x = Real.exp (2*t x)*l^3 := by
    simp [profileBochnerWeightInChart,hq,l,t]
  have hu' : conformalWeight 1 scale hs j = Real.exp (2*t x)*l := by
    simp [conformalWeight,hD,← ht,l]
  have hnorm : tensorNormSq 1 H = l^2 * tensorNormSq 1 B := by rw [← hb]; exact norm_scaled _ _
  unfold correctedDivergenceDensity
  dsimp only
  rw [hW,hdiv]
  simp only [hzero,zero_mul,Finset.sum_const_zero,add_zero,hregular,Finset.sum_add_distrib,hsum,
    ← Finset.mul_sum,← tensorTrace_one,hsumH,hnorm,hu']
  dsimp only [w,chartTraceMultiplier,l,t,γ]
  ring

end JSPPenrose.FixedProfileJet
