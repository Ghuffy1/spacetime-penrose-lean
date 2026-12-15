module

public import LocalCordes
public import PowerFreezing
import all PowerFreezing
import all Freezing.FromValues
import all Freezing.Axis
import all ProofAffine.GradientAffine

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity SmoothCoordinateChart CoupledWarp
open scoped Topology ContDiff ENNReal RealInnerProductSpace Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem normalized_derivative_at {f : SpatialPoint → ℝ} {x : SpatialPoint}
    (hf : DifferentiableAt ℝ f x) (p : SpatialPoint →L[ℝ] ℝ) (b σ : ℝ) :
    fderiv ℝ (normalizedAffineError f p b σ) x = σ⁻¹ • (fderiv ℝ f x-p) := by
  have ha : HasFDerivAt (fun y : SpatialPoint => p y+b) p x := p.hasFDerivAt.add_const b
  exact ((hf.hasFDerivAt.sub ha).const_smul σ⁻¹).fderiv

private theorem normalized_partial_at {f : SpatialPoint → ℝ} {x : SpatialPoint} {U : Set SpatialPoint}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U)
    (p : SpatialPoint →L[ℝ] ℝ) (b σ : ℝ) (i j : SpatialIndex) :
    partialD i (partialD j (normalizedAffineError f p b σ)) x =
      σ⁻¹ * partialD i (partialD j f) x := by
  let w := normalizedAffineError f p b σ
  have hf' := hf.contDiffAt (hU.mem_nhds hx)
  have hw : ContDiffAt ℝ 2 w x := contDiffAt_const.mul (hf'.sub (p.contDiff.contDiffAt.add contDiffAt_const))
  have heq : fderiv ℝ w =ᶠ[𝓝 x] fun y => σ⁻¹ • (fderiv ℝ f y-p) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact normalized_derivative_at ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) p b σ
  have hD := ((hf'.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hjet : fderiv ℝ (fderiv ℝ w) x = σ⁻¹ • fderiv ℝ (fderiv ℝ f) x :=
    heq.fderiv_eq.trans ((hD.sub_const p).const_smul σ⁻¹).fderiv
  change partialDerivative i (partialDerivative j w) x = σ⁻¹ * partialDerivative i (partialDerivative j f) x
  rw [Elliptic.secondPartial_eq_fderiv_fderiv hw, Elliptic.secondPartial_eq_fderiv_fderiv hf',hjet]
  rfl

private theorem normalized_principal_at (A : TensorField) {f : SpatialPoint → ℝ} {x : SpatialPoint}
    {U : Set SpatialPoint} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U)
    (p : SpatialPoint →L[ℝ] ℝ) (b σ : ℝ) :
    principalValue A (normalizedAffineError f p b σ) x = σ⁻¹ * principalValue A f x := by
  simp only [principalValue,normalized_partial_at hU hf hx p b σ]
  simp_rw [show ∀ i j, A x i j * (σ⁻¹ * partialD i (partialD j f) x) =
    σ⁻¹ * (A x i j * partialD i (partialD j f) x) by intros; ring, ←Finset.mul_sum]
  ring

private theorem principal_continuous_local {w : SpatialPoint → ℝ} {U O : Set SpatialPoint}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U) (hOU : O ⊆ U)
    {A : TensorField} (h : ∀ i j, ContinuousOn (fun y => A y i j) O) :
    ContinuousOn (principalValue A w) O := by
  have h₁ (i : SpatialIndex) : ContDiffOn ℝ 1 (partialD i w) U :=
    (hw.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  apply ContinuousOn.neg
  apply continuousOn_finsetSum; intro i _
  apply continuousOn_finsetSum; intro j _
  exact (h i j).mul ((((h₁ j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hOU)

private theorem normalized_gradient_at {f : SpatialPoint → ℝ} {x : SpatialPoint}
    (hf : DifferentiableAt ℝ f x) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    gradient f x = (InnerProductSpace.toDual ℝ SpatialPoint).symm p +
      σ • gradient (normalizedAffineError f p b σ) x := by
  unfold gradient
  rw [normalized_derivative_at hf, map_smul, map_sub, smul_smul, mul_inv_cancel₀ hσ, one_smul]
  abel
/-- From value flatness and a source bounded at the same amplitude scale, actual elliptic
profiles have uniformly bounded normalized gradient and Hessian energies. Their fixed-axis
residual tends to zero in L¹ with metric distortion and affine amplitude. -/
theorem local_chart_freezing_from_values (center : SpatialPoint) {r R ℓ S : ℝ}
    (hr : 0 ≤ r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) :
    ∃ H ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U → 1/2 ≤ ‖p‖ → 0<σ → 0≤e → e≤ℓ/54 →
      let O := closedBall center R
      let I := closedBall center r

      let χ := axialCoefficient c data scale hs Z f
      let w := normalizedAffineError f p b σ
      let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
      let B := fun y => axialPrincipalMatrix (χ y) (normalize v)
      let s := fun y => σ⁻¹*ordinarySource c data scale τ a hs Z f K y
      let res := fun y => principalValue B w y-s y
      (∀ y ∈ O, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ e) →
      (∀ y ∈ O, ℓ ≤ χ y) → (∀ y ∈ O, |f y-(p y+b)| ≤ σ) →
      (∀ y ∈ O, |s y| ≤ S) →
      (∀ y ∈ O, FixedProfileJet.ChartTraceEquation c data scale τ a hs Z f K y) →
      (∫ y in I, hessianSquare w y) ≤ H ∧ (∫ y in I, ‖gradient w y‖^2) ≤ D ∧
      IntegrableOn res I ∧ (∫ y in I, |res y|) ≤
        27*e*(volume.real I+H)+24*σ*(D+H) ∧
      IntegrableOn (fun y => res y^2) I ∧ (∫ y in I, res y^2) ≤ 1800*H := by
  let d := 1-ℓ/2
  have hd : 0 ≤ d := by dsimp only [d]; linarith only [hℓ₁]
  have hd' : d < 1 := by dsimp only [d]; linarith only [hℓ]
  obtain ⟨H,hH,D,hD,henergies⟩ := local_cordes_energies 3 d (by norm_num) hd hd' center
    (amplitude:=1) (sourceBound:=S) hr hrR (by norm_num) hS
  refine ⟨H,hH,D,hD,?_⟩
  intro c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ O I χ w v B s res
    hmetric hlow hflat hsBd htrace
  let A : TensorField := FixedProfileJet.chartHeightAxial c data scale hs Z f
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  have hw : ContDiffOn ℝ 2 w U := contDiffOn_const.mul (hf.sub (p.contDiff.contDiffOn.add contDiffOn_const))
  obtain ⟨hχ,hA⟩ := chart_axial_continuous c data scale hs ho hu hZ hf
  have hA₁ (i j : SpatialIndex) : ContinuousOn (fun y => A y i j) O := (hA i j).mono hOU
  let A' : TensorField := fun y i j => O.indicator (fun x => A x i j) y
  have hAe (y : SpatialPoint) (hy : y ∈ O) : A' y = A y := by ext i j; exact indicator_of_mem hy _
  have hAm (i j : SpatialIndex) : AEStronglyMeasurable (fun y => A' y i j) volume :=
    (aestronglyMeasurable_indicator_iff isClosed_closedBall.measurableSet).mpr
      ((hA₁ i j).aestronglyMeasurable isClosed_closedBall.measurableSet)
  have hclass (y : SpatialPoint) (hy : y ∈ O) : principalValue A w y=s y := by
    have hsrc := chart_principal_eq_ordinary_source c data scale τ a hs Z f K (hu (hOU hy))
      (hf.contDiffAt (ho.mem_nhds (hOU hy))) (htrace y hy)
    exact (normalized_principal_at A ho hf (hOU hy) p b σ).trans (congrArg (σ⁻¹ * ·) hsrc)
  have hclass' (y : SpatialPoint) (hy : y ∈ O) : principalValue A' w y=s y := by
    simpa only [principalValue,hAe y hy] using hclass y hy
  have hsc : ContinuousOn s O := (principal_continuous_local ho hw hOU hA₁).congr (fun y hy => (hclass y hy).symm)
  have hf' (y : SpatialPoint) (hy : y ∈ O) : |w y| ≤ 1 := normalizedAffineError_value_bound f p b hσ y (hflat y hy)
  have hdef (y : SpatialPoint) (hy : y ∈ O) : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (A' y i j - (1:CovariantTensor) i j)^2) ≤ d^2 := by
    obtain ⟨_,hc,ha⟩ := chart_axial_factorization c data scale hs Z f y (hu (hOU hy))
    rw [hAe y hy]
    change (∑ i : SpatialIndex, ∑ j : SpatialIndex, ((fun i j => FixedProfileJet.chartHeightAxial c data scale hs Z f y i j) i j-(1:CovariantTensor) i j)^2) ≤ _
    simp_rw [ha]
    exact metric_axial_cordes_defect_le _ _ ℓ hℓ (hlow y hy) hc _ e he heℓ (hmetric y hy)
  have hentries (y : SpatialPoint) (hy : y ∈ O) (i j : SpatialIndex) : |A' y i j| ≤ 3 := by
    let L := fun i j : SpatialIndex => (A' y i j-(1:CovariantTensor) i j)^2
    have hi : L i j ≤ ∑ k : SpatialIndex, L i k :=
      Finset.single_le_sum (f:=L i) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have hj : (∑ k : SpatialIndex, L i k) ≤ ∑ m : SpatialIndex, ∑ k : SpatialIndex, L m k :=
      Finset.single_le_sum (f:=fun m => ∑ k : SpatialIndex, L m k) (fun m _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hsmall : |A' y i j-(1:CovariantTensor) i j| ≤ d := (sq_le_sq₀ (abs_nonneg _) hd).mp
      (by rw [sq_abs]; exact hi.trans (hj.trans (hdef y hy)))
    have hone : |(1:CovariantTensor) i j| ≤ 1 := by by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
    have hx : |A' y i j| ≤ |A' y i j-(1:CovariantTensor) i j|+|(1:CovariantTensor) i j| := by
      simpa only [sub_zero] using abs_sub_le (A' y i j) ((1:CovariantTensor) i j) 0
    exact hx.trans ((add_le_add hsmall hone).trans (by linarith only [hd']))
  have hAc' (i j : SpatialIndex) : ContinuousOn (fun y => A' y i j) O :=
    (hA₁ i j).congr fun y hy => by rw [hAe y hy]
  obtain ⟨hHess',hGrad'⟩ := henergies A' w U ho hOU hw hAm hAc' hf'
    (fun y hy => (hclass' y hy).symm ▸ hsBd y hy) hdef hentries
  refine ⟨hHess',hGrad',?_⟩
  have hB (i j : SpatialIndex) : ContinuousOn (fun y => B y i j) O := by
    have hch : ContinuousOn χ O := hχ.mono hOU
    change ContinuousOn (fun y => (1:CovariantTensor) i j-(1-χ y)*(normalize v i * normalize v j)) O
    exact continuousOn_const.sub ((continuousOn_const.sub hch).mul continuousOn_const)
  have hres : ContinuousOn res I := ((principal_continuous_local ho hw hOU hB).sub hsc).mono hIO
  refine ⟨hres.integrableOn_compact (isCompact_closedBall _ _),?_⟩
  have hIU : I ⊆ U := hIO.trans hOU
  have hHi := ((GradientAffine.hessianSquare_continuousOn ho hw).mono hIU).integrableOn_compact
    (μ:=volume) (isCompact_closedBall center r)
  have hgc : ContinuousOn (fun x => ‖gradient w x‖^2) I := by
    simp only [gradient,LinearIsometryEquiv.norm_map]
    exact (((hw.continuousOn_fderiv_of_isOpen ho (by norm_num)).mono hIU).norm.pow 2)
  have hGi := hgc.integrableOn_compact (μ:=volume) (isCompact_closedBall center r)
  let _ : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr (isCompact_closedBall center r).measure_ne_top
  have hi₁ : IntegrableOn (fun y => 1+hessianSquare w y) I := (integrable_const 1).add hHi
  have hi₂ : IntegrableOn (fun y => ‖gradient w y‖^2+hessianSquare w y) I := hGi.add hHi
  have hpt (y : SpatialPoint) (hy : y ∈ I) : |res y| ≤ 27*e*(1+hessianSquare w y)+24*σ*(‖gradient w y‖^2+hessianSquare w y) := by
    let F : CovariantTensor := fun i j => partialD i (partialD j w) y
    obtain ⟨hc,hc',hax⟩ := chart_axial_factorization c data scale hs Z f y (hu (hOU (hIO hy)))
    have hrec := normalized_gradient_at ((hf.contDiffAt (ho.mem_nhds (hIU hy))).differentiableAt (by norm_num)) p b hσ.ne'
    have hdiff : res y = matrixContraction (metricAxialPrincipal (c.metricInCoordinates data y)⁻¹ (χ y) (gradient f y)-B y) F := by
      change principalValue B w y-s y=_
      rw [←hclass y (hIO hy),contraction_sub,←hax]
      change -matrixContraction (B y) F- -matrixContraction (A y) F = _
      ring
    rw [hdiff,hrec]
    have hb := linear_residual_bound he (by linarith only [heℓ,hℓ₁]) (hmetric y (hIO hy)) hc.le hc' hσ.le
      v (gradient w y) (by simpa only [v,LinearIsometryEquiv.norm_map] using hp) (H:=F)
    change _ ≤ 27*e*(1+hessianMagnitude w y^2)+24*σ*(‖gradient w y‖^2+hessianMagnitude w y^2) at hb
    simpa only [hessian_magnitude_square] using hb
  have hfin := setIntegral_mono_on (hres.abs.integrableOn_compact (isCompact_closedBall _ _))
    ((hi₁.const_mul (27*e)).add (hi₂.const_mul (24*σ))) isClosed_closedBall.measurableSet hpt
  change _ ≤ ∫ y in I, 27*e*(1+hessianSquare w y)+24*σ*(‖gradient w y‖^2+hessianSquare w y) at hfin
  rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _),integral_const_mul,integral_const_mul,
    integral_add (integrable_const _) hHi,integral_add hGi hHi,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at hfin
  refine ⟨hfin.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hHess') (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hGrad' hHess') (by positivity))),?_⟩
  have h2i := (hres.pow 2).integrableOn_compact (μ:=volume) (isCompact_closedBall center r)
  refine ⟨h2i,?_⟩
  have hpt₂ (y : SpatialPoint) (hy : y ∈ I) : res y^2 ≤ 1800*hessianSquare w y := by
    let G := (c.metricInCoordinates data y)⁻¹
    let x := gradient f y
    let F : CovariantTensor := fun i j => partialD i (partialD j w) y
    let Δ := ‖normalize x-normalize v‖
    have he' : e ≤ 1/2 := by linarith only [heℓ,hℓ₁]
    have hΔ : Δ ≤ 2 := (norm_sub_le _ _).trans
      (by linarith only [norm_normalize_le_one x,norm_normalize_le_one v])
    have henergy := hessianSquare_nonnegative w y
    obtain ⟨hc,hc',hax⟩ := chart_axial_factorization c data scale hs Z f y (hu (hIU hy))
    let flat := matrixContraction (B y) F
    let moving := matrixContraction (axialPrincipalMatrix (χ y) (normalize x)) F
    let actual := matrixContraction (metricAxialPrincipal G (χ y) x) F
    have hdiff : res y = actual-flat := by
      change principalValue B w y - s y = _
      rw [←hclass y (hIO hy)]
      dsimp only [actual,flat,x,G,χ]
      rw [←hax]
      change -matrixContraction (B y) F- -matrixContraction (A y) F = _
      ring
    have hm := metric_axial_contraction_difference_sq_le G (χ y) hc.le hc' x (1/2)
      (by norm_num) (by norm_num) ((hmetric y (hIO hy)).trans he') F
    have ha := axial_principal_contraction_error_sq_le (χ y) hc.le hc' (normalize x) (normalize v)
      (norm_normalize_le_one _) (norm_normalize_le_one _) F
    rw [contraction_sub] at hm ha
    change (actual-moving)^2 ≤ 729*(1/2:ℝ)^2*hessianSquare w y at hm
    change (moving-flat)^2 ≤ 36*Δ^2*hessianSquare w y at ha
    have hd₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hΔ 2) henergy
    change Δ^2*hessianSquare w y ≤ 2^2*hessianSquare w y at hd₂
    rw [hdiff]
    nlinarith only [hm,ha,hd₂,henergy,sq_nonneg (actual-2*moving+flat)]
  have h := setIntegral_mono_on h2i (hHi.const_mul 1800) isClosed_closedBall.measurableSet hpt₂
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hHess' (by norm_num))

/-- Every subquadratic norm of the frozen-axis residual is small at an affine approximation.
Thresholds are chosen before the profile, without any higher Hessian moment. -/
theorem local_subquadratic_freezing_from_values (center : SpatialPoint) {r R ℓ S θ ξ : ℝ}
    (hr : 0≤r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) (hθ : 0<θ) (hθ' : θ<1) (hξ : 0<ξ) :
    ∃ δ > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U → 1/2 ≤ ‖p‖ → 0<σ → σ≤δ →
      let O := closedBall center R
      let I := closedBall center r
      let χ := axialCoefficient c data scale hs Z f
      let w := normalizedAffineError f p b σ
      let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
      let B := fun y => axialPrincipalMatrix (χ y) (normalize v)
      let s := fun y => σ⁻¹*ordinarySource c data scale τ a hs Z f K y
      let res := fun y => principalValue B w y-s y
      (∀ y ∈ O, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ δ) →
      (∀ y ∈ O, ℓ ≤ χ y) → (∀ y ∈ O, |f y-(p y+b)| ≤ σ) → (∀ y ∈ O, |s y| ≤ S) →
      (∀ y ∈ O, FixedProfileJet.ChartTraceEquation c data scale τ a hs Z f K y) →
      IntegrableOn (fun y => |res y|^(1+θ)) I ∧ (∫ y in I, |res y|^(1+θ)) ≤ ξ := by
  obtain ⟨H,hH,D,hD,hvalues⟩ := local_chart_freezing_from_values (M:=M) center hr hrR hℓ hℓ₁ hS
  let C := 1800*H
  have hC : 0≤C := by dsimp only [C]; positivity
  let W := 1+2*C/ξ
  have hW : 0<W := by dsimp only [W]; positivity
  let T := W^((1-θ)⁻¹)
  have hT : 0<T := Real.rpow_pos_of_pos hW _
  have ht : T^(1-θ) = W := Real.rpow_inv_rpow hW.le (by linarith only [hθ'])
  have htail : (1/T^(1-θ))*C≤ξ/2 := by
    rw [ht,div_mul_eq_mul_div,div_le_iff₀ hW]
    have hWξ : W*ξ=ξ+2*C := by dsimp only [W]; field_simp [hξ.ne']
    nlinarith only [hWξ,hξ]
  let K₀ := 27*(volume.real (closedBall center r)+H)+24*(D+H)
  have hK : 0≤K₀ := by dsimp only [K₀]; positivity
  let δ := min (ℓ/54) (ξ/(2*(T^θ*K₀+1)))
  have hd : 0<δ := lt_min (div_pos hℓ (by norm_num)) (div_pos hξ (by positivity))
  have hde : δ≤ℓ/54 := min_le_left _ _
  have hδ : δ*(2*(T^θ*K₀+1))≤ξ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hd,?_⟩
  intro c data scale τ a hs Z f K U p b σ ho hu hOU hZ hf hp hσ hσδ O I χ w v B s res hmetric hlow hflat hsBd htrace
  have hIO : I⊆O := closedBall_subset_closedBall hrR.le
  obtain ⟨_,_,hri,hsmall,h2i,h2⟩ := hvalues c data scale τ a hs Z f K U p b σ δ ho hu hOU hZ hf hp hσ hd.le hde
    hmetric hlow hflat hsBd htrace
  have h1 : (∫ y in I, |res y|) ≤ δ*K₀ := by
    apply hsmall.trans
    dsimp only [K₀]
    nlinarith only [mul_le_mul_of_nonneg_right hσδ (add_nonneg hD hH)]
  let F := fun y => T^θ*|res y|+(1/T^(1-θ))*res y^2
  have hi₁ := hri.norm.const_mul (T^θ)
  have hi₁' : IntegrableOn (fun y => T^θ*|res y|) I := hi₁
  have hi₂ := h2i.const_mul (1/T^(1-θ))
  have hi : IntegrableOn F I := hi₁'.add hi₂
  have hpt (y : SpatialPoint) : |res y|^(1+θ)≤F y := by
    simpa only [F,sq_abs] using interpolate_at_level (abs_nonneg (res y)) hT hθ hθ'
  have hpos (y : SpatialPoint) := Real.rpow_nonneg (abs_nonneg (res y)) (1+θ)
  have hmeas := (Real.continuous_rpow_const (by positivity : (0:ℝ)≤1+θ)).comp_aestronglyMeasurable hri.norm.aestronglyMeasurable
  have hpi : IntegrableOn (fun y => |res y|^(1+θ)) I := hi.mono' hmeas
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hpos y)] using hpt y)
  refine ⟨hpi,?_⟩
  have him := integral_mono hpi hi hpt
  change _ ≤ ∫ y in I, T^θ*|res y|+(1/T^(1-θ))*res y^2 at him
  rw [integral_add hi₁' hi₂,integral_const_mul,integral_const_mul] at him
  apply him.trans
  have hl := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hT.le θ)
  have hh := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1/T^(1-θ) by positivity)
  nlinarith only [hl,hh,htail,hδ,hd]

end JSPPenrose.FixedAxisFreezing

#print axioms JSPPenrose.FixedAxisFreezing.local_chart_freezing_from_values
#print axioms JSPPenrose.FixedAxisFreezing.local_subquadratic_freezing_from_values
