module

public import JSPPenrose.MetricAxialPrincipal
public import JSPPenrose.AffineErrorNormalization
public import ProfileEstimates.GradientPhase
import all ProfileEstimates.ChartAxialDerivative
import all ProfileEstimates.UniformProfileRegularity

@[expose] public section

noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity SmoothCoordinateChart CoupledWarp
open scoped Topology ContDiff ENNReal RealInnerProductSpace Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def axialCoefficient (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (y : SpatialPoint) : ℝ :=
  let t := c.profileHeightInChart data scale hs Z f y
  let q := c.profileSlopeSquareInChart data f y
  let b := 4 / ((profileSlope scale t+4)*(profileLapse scale t)^2)
  b/(b+q)

/-- Even at a critical point the true chart principal part is the axial matrix of the Euclidean
coordinate gradient, with a scalar axial coefficient that can vary with the prescribed field. -/
theorem chart_axial_factorization (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (y : SpatialPoint) (hy : y ∈ c.chart.target) :
    let G := (c.metricInCoordinates data y)⁻¹
    let χ := axialCoefficient c data scale hs Z f y
    0 < χ ∧ χ ≤ 1 ∧ (fun i j => FixedProfileJet.chartHeightAxial c data scale hs Z f y i j) =
      metricAxialPrincipal G χ (gradient f y) := by
  intro G χ
  let t := c.profileHeightInChart data scale hs Z f y
  let q := c.profileSlopeSquareInChart data f y
  let b := FixedProfileJet.offset scale t
  have hb : 0 < b := FixedProfileJet.offset_pos scale hs _
  have hq : 0 ≤ q := c.profileSlopeSquareInChart_nonneg data f hy
  have hsum : 0 < b+q := by positivity
  have hid : χ = b/(b+q) := rfl
  refine ⟨hid ▸ div_pos hb hsum,hid ▸ (div_le_one hsum).mpr (by linarith),?_⟩
  let v := gradient f y
  have hqv : inner ℝ (Elliptic.matrixCLM G v) v = q := by rw [real_inner_comm]; rfl
  have hgrad (j : SpatialIndex) : (fderiv ℝ f y) (spatialDirection j) = v j := by
    rw [←inner_gradient_left]
    simpa only [EuclideanSpace.basisFun_apply,spatialDirection] using (EuclideanSpace.inner_basisFun_real SpatialIndex v j)
  have hg (j : SpatialIndex) : jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) j =
      Elliptic.matrixCLM G v j := by
    rw [Elliptic.matrixCLM_apply]
    unfold jetGradient
    exact Finset.sum_congr rfl (fun i _ => by rw [hgrad])
  have hproj := FixedProfileJet.inv_offset_add scale hs t q hq
  change _ = (b+q)⁻¹ at hproj
  ext i j
  change FixedProfileJet.chartHeightAxial c data scale hs Z f y i j = metricAxialPrincipal G χ v i j
  rw [show FixedProfileJet.chartHeightAxial c data scale hs Z f y i j =
    G i j - (b+q)⁻¹ * Elliptic.matrixCLM G v i * Elliptic.matrixCLM G v j by
      unfold FixedProfileJet.chartHeightAxial; dsimp only; rw [←hproj,hg,hg]]
  simp only [metricAxialPrincipal,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,axialProjection,hqv]
  by_cases hz : q=0
  · have hv : v=0 := by
      by_contra hnv
      have hPD := (c.metricInCoordinates_posDef data hy).inv
      have hne : WithLp.ofLp v ≠ 0 := fun he => hnv (PiLp.ext fun j => congrFun he j)
      have hp := hPD.dotProduct_mulVec_pos hne
      have hi : 0 < inner ℝ v (Elliptic.matrixCLM G v) := by
        rw [Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
        simpa only [star_trivial] using hp
      rw [real_inner_comm,hqv,hz] at hi
      exact hi.false
    simp [hv]
  · have hd : (1-χ)/q=(b+q)⁻¹ := by rw [hid]; field_simp [hz,hsum.ne']; ring
    rw [hd]; ring

private theorem contraction_sub (A B H : CovariantTensor) :
    matrixContraction (A-B) H = matrixContraction A H - matrixContraction B H := by
  simp [matrixContraction,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

/-- Square residual after replacing the moving axis by a nonzero reference slope. The axial
coefficient itself is unchanged. T separates the bounded Hessian part and its higher moment. -/
theorem truncated_axial_residual {G H : CovariantTensor} {χ e σ T β : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1/2) (hG : ‖Elliptic.matrixCLM G-1‖ ≤ e)
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) (hσ : 0 ≤ σ) (hT : 0 < T) (hβ : 0 < β)
    (p v : SpatialPoint) (hp : 1/2 ≤ ‖p‖) :
    let x := p+σ • v
    let h := Real.sqrt (∑ i : SpatialIndex, ∑ j : SpatialIndex, H i j^2)
    (matrixContraction (metricAxialPrincipal G χ x-axialPrincipalMatrix χ (normalize p)) H)^2 ≤
      1458*e^2*h^2+1152*σ^2*T^2*‖v‖^2+288/T^β*h^(2+β) := by
  intro x h
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hh₂ : h^2 = ∑ i : SpatialIndex, ∑ j : SpatialIndex, H i j^2 := Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let D := ‖normalize x-normalize p‖
  have hn (w : SpatialPoint) : ‖normalize w‖ ≤ 1 := by
    by_cases h0 : w=0
    · simp [h0]
    · exact (norm_normalize h0).le
  have hd := axis_direction_affine_perturbation p v (normalize x) σ (1/2) hσ (by norm_num) hp (hn _) (norm_smul_normalize x)
  have hD : 0 ≤ D := norm_nonneg _
  have hd₂ : D ≤ 2 := hd.1
  have hdσ : D ≤ 4*σ*‖v‖ := by simpa only [show (2:ℝ)/(1/2)=4 by norm_num] using hd.2
  have htail : 0 ≤ 4/T^β*h^(2+β) := by positivity
  have hcut : D^2*h^2 ≤ 16*σ^2*T^2*‖v‖^2 + 4/T^β*h^(2+β) := by
    by_cases hc : h ≤ T
    · have hs := mul_le_mul (pow_le_pow_left₀ hD hdσ 2) (pow_le_pow_left₀ hh hc 2) (sq_nonneg _) (sq_nonneg _)
      nlinarith only [htail,hs]
    · have hlarge : T^β ≤ h^β := Real.rpow_le_rpow hT.le (le_of_not_ge hc) hβ.le
      have hpwr : h^(2+β) = h^2 * h^β := by rw [Real.rpow_add (hT.trans (lt_of_not_ge hc)),Real.rpow_two]
      have hratio : 4*h^2 ≤ 4/T^β*h^(2+β) := by
        rw [hpwr,div_mul_eq_mul_div,le_div_iff₀ (Real.rpow_pos_of_pos hT _)]
        nlinarith only [mul_le_mul_of_nonneg_left hlarge (sq_nonneg h)]
      have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD hd₂ 2) (sq_nonneg h)
      nlinarith only [hratio,hs,mul_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg T)) (sq_nonneg ‖v‖)]
  have hm := metric_axial_contraction_difference_sq_le G χ hχ hχ' x e he he' hG H
  have ha := axial_principal_contraction_error_sq_le χ hχ hχ' (normalize x) (normalize p) (hn _) (hn _) H
  rw [←hh₂] at hm ha
  change _ ≤ 36*D^2*h^2 at ha
  rw [contraction_sub] at hm ha ⊢
  let A := matrixContraction (metricAxialPrincipal G χ x) H
  let B := matrixContraction (axialPrincipalMatrix χ (normalize x)) H
  let C := matrixContraction (axialPrincipalMatrix χ (normalize p)) H
  change (A-C)^2 ≤ _
  change (A-B)^2 ≤ _ at hm
  change (B-C)^2 ≤ _ at ha
  calc (A-C)^2 ≤ 2*(A-B)^2+2*(B-C)^2 := by nlinarith only [sq_nonneg (A-2*B+C)]
       _ ≤ 1458*e^2*h^2+72*(D^2*h^2) := by nlinarith only [hm,ha]
       _ ≤ 1458*e^2*h^2+72*(16*σ^2*T^2*‖v‖^2+4/T^β*h^(2+β)) :=
         add_le_add le_rfl (mul_le_mul_of_nonneg_left hcut (by norm_num : (0:ℝ) ≤ 72))
       _ = _ := by ring
  

/-- The source for the negative, ordinary-coordinate principal operator. The Christoffel
contribution has the same sign as the normalized capillary-tensor load. -/
def ordinarySource (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (K : TensorField) (y : SpatialPoint) : ℝ :=
    -FixedProfileJet.chartNormalizedFirstForcing c data scale τ a hs f Z K y -
      matrixContraction (FixedProfileJet.chartHeightAxial c data scale hs Z f y)
        (fun i j => ∑ k, coordinateChristoffel (c.metricInCoordinates data) y k i j *
          (fderiv ℝ f y) (spatialDirection k))

theorem chart_principal_eq_ordinary_source (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) (hf : ContDiffAt ℝ 2 f y)
    (htrace : FixedProfileJet.ChartTraceEquation c data scale τ a hs Z f K y) :
    principalValue (FixedProfileJet.chartHeightAxial c data scale hs Z f) f y =
      ordinarySource c data scale τ a hs Z f K y := by
  let g := c.metricInCoordinates data
  let A := FixedProfileJet.chartHeightAxial c data scale hs Z f y
  let H := jetHessian g y (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y)
  let C : CovariantTensor := fun i j => ∑ k, coordinateChristoffel g y k i j *
    (fderiv ℝ f y) (spatialDirection k)
  have hH (i j : SpatialIndex) : partialD i (partialD j f) y = H i j+C i j := by
    change partialD i (partialD j f) y = _-C i j + C i j
    rw [sub_add_cancel]
    exact Elliptic.secondPartial_eq_fderiv_fderiv hf i j
  have ht : FixedProfileJet.chartProjectedTrace c data scale hs Z f y = matrixContraction A H := by
    dsimp only [A,H,FixedProfileJet.chartProjectedTrace,FixedProfileJet.chartHeightAxial,matrixContraction, tensorTrace]
    simp only [Fin.sum_univ_three,sub_mul,mul_add]
    ring
  have heq := FixedProfileJet.chart_projected_trace_eq_forcing c data scale τ a hs f Z K y hy htrace
  rw [ht] at heq
  change -(∑ i, ∑ j, A i j * partialD i (partialD j f) y) = -_ - matrixContraction A C
  simp_rw [hH,mul_add,Finset.sum_add_distrib]
  change -(matrixContraction A H+matrixContraction A C) = _
  rw [heq]; ring

def hessianMagnitude (w : SpatialPoint → ℝ) (y : SpatialPoint) : ℝ := Real.sqrt (hessianSquare w y)

/-- Quantitative freezing for the actual trace equation. All integrals concern the normalized
affine error w. A higher moment makes the contribution of the high-Hessian set small, uniformly
over the scalar axial coefficient. -/
theorem chart_fixed_axis_residual (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
    {O : Set SpatialPoint} (hO : MeasurableSet O) (hU : O ⊆ c.chart.target)
    (hf : ContDiff ℝ ∞ f) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ) {σ e T β : ℝ}
    (hσ : 0 < σ) (he : 0 ≤ e) (he' : e ≤ 1/2) (hT : 0 < T) (hβ : 0 < β)
    (hp : 1/2 ≤ ‖p‖)
    (hginv : ∀ y ∈ O, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ -1‖ ≤ e)
    (htrace : ∀ y ∈ O, FixedProfileJet.ChartTraceEquation c data scale τ a hs Z f K y) :
    let w := normalizedAffineError f p b σ
    let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
    let B := fun y => axialPrincipalMatrix (axialCoefficient c data scale hs Z f y) (normalize v)
    let R := fun y => principalValue B w y - σ⁻¹*ordinarySource c data scale τ a hs Z f K y
    ∀ (hR : AEStronglyMeasurable R (volume.restrict O)),
      IntegrableOn (fun y => hessianMagnitude w y ^ 2) O →
      IntegrableOn (fun y => ‖gradient w y‖ ^ 2) O →
      IntegrableOn (fun y => hessianMagnitude w y ^ (2+β)) O →
      MemLp R 2 (volume.restrict O) ∧
      (∫ y in O, R y^2) ≤ 1458*e^2*(∫ y in O, hessianMagnitude w y^2) +
        1152*σ^2*T^2*(∫ y in O, ‖gradient w y‖^2) +
        288/T^β*(∫ y in O, hessianMagnitude w y^(2+β)) := by
  intro w v B R hR hi hg hm
  let U := fun y => 1458*e^2*hessianMagnitude w y^2+1152*σ^2*T^2*‖gradient w y‖^2+
    288/T^β*hessianMagnitude w y^(2+β)
  have hU₁ := hi.const_mul (1458*e^2)
  have hU₂ := hg.const_mul (1152*σ^2*T^2)
  have hU₃ := hm.const_mul (288/T^β)
  have hUi : IntegrableOn U O := (hU₁.add hU₂).add hU₃
  have hd := hf.differentiable (by simp)
  have hp' : 1/2 ≤ ‖v‖ := by simpa only [v,LinearIsometryEquiv.norm_map] using hp
  have hpt (y : SpatialPoint) (hy : y ∈ O) : R y^2 ≤ U y := by
    let G := (c.metricInCoordinates data y)⁻¹
    let χ := axialCoefficient c data scale hs Z f y
    let H : CovariantTensor := fun i j => partialD i (partialD j w) y
    obtain ⟨hχ,hχ',hA⟩ := chart_axial_factorization c data scale hs Z f y (hU hy)
    have hsrc := chart_principal_eq_ordinary_source c data scale τ a hs Z f K (hU hy)
      ((hf.of_le (by norm_num)).contDiffAt) (htrace y hy)
    have hn := normalizedAffineError_principal (FixedProfileJet.chartHeightAxial c data scale hs Z f)
      f hf p b σ y
    have hrec := normalizedAffineError_gradient_reconstruction f hd p b hσ.ne' y
    have hdiff : R y = matrixContraction (metricAxialPrincipal G χ (gradient f y)-B y) H := by
      change principalValue B w y-σ⁻¹*ordinarySource c data scale τ a hs Z f K y=_
      rw [←hsrc,←hn,contraction_sub,←hA]
      change -matrixContraction (B y) H- -matrixContraction _ H = _
      ring
    rw [hdiff,hrec]
    exact truncated_axial_residual he he' (hginv y hy) hχ.le hχ' hσ.le hT hβ v (gradient w y) hp'
  have hRi : IntegrableOn (fun y => R y^2) O := hUi.mono' (hR.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable <|
    (ae_restrict_mem hO).mono fun y hy => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (R y))] using hpt y hy
  refine ⟨(memLp_two_iff_integrable_sq hR).mpr hRi,?_⟩
  have hh := setIntegral_mono_on hRi hUi hO hpt
  change _ ≤ ∫ y in O, 1458*e^2*hessianMagnitude w y^2+1152*σ^2*T^2*‖gradient w y‖^2+
    288/T^β*hessianMagnitude w y^(2+β) at hh
  have h12 : IntegrableOn (fun y => 1458*e^2*hessianMagnitude w y^2+1152*σ^2*T^2*‖gradient w y‖^2) O := hU₁.add hU₂
  rwa [integral_add h12 hU₃,integral_add hU₁ hU₂,
    integral_const_mul,integral_const_mul,integral_const_mul] at hh

end JSPPenrose.FixedAxisFreezing
