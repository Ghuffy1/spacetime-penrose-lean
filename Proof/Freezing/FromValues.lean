module

public import Freezing.Axis
import all Freezing.Axis
public import JSPPenrose.BoundedValueGradientEnergy
public import JSPPenrose.MetricAxialCordes
import all ProfileEstimates.ChartAxialDerivative

@[expose] public section

noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity SmoothCoordinateChart CoupledWarp
open scoped Topology ContDiff ENNReal RealInnerProductSpace Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem norm_normalize_le_one (v : SpatialPoint) : ‖normalize v‖ ≤ 1 := by
  by_cases hz : v=0
  · simp [hz]
  · exact (norm_normalize hz).le

private theorem hessian_magnitude_square (w : SpatialPoint → ℝ) (y : SpatialPoint) :
    hessianMagnitude w y^2=hessianSquare w y := Real.sq_sqrt (hessianSquare_nonnegative _ _)

private theorem principal_continuous {w : SpatialPoint → ℝ} (hw : ContDiff ℝ ∞ w)
    {A : TensorField} {O : Set SpatialPoint} (h : ∀ i j, ContinuousOn (fun y => A y i j) O) :
    ContinuousOn (principalValue A w) O := by
  apply ContinuousOn.neg
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact (h i j).mul ((contDiff_partialD (contDiff_partialD hw j) i).continuous.continuousOn)

private theorem chart_axial_continuous (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    {Z f : SpatialPoint → ℝ} (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (axialCoefficient c data scale hs Z f) U ∧
    ∀ i j, ContinuousOn (fun y => FixedProfileJet.chartHeightAxial c data scale hs Z f y i j) U := by
  let t := c.profileHeightInChart data scale hs Z f
  let q := c.profileSlopeSquareInChart data f
  let b := fun y => FixedProfileJet.offset scale (t y)
  have hq (y : SpatialPoint) (hy : y ∈ U) := c.profileSlopeSquareInChart_nonneg data f (hu hy)
  have hb (y : SpatialPoint) : 0 < b y := FixedProfileJet.offset_pos _ hs _
  have htc := c.profileHeightInChart_contDiffOn data scale hs ho hu hZ hf
  have bq (y : SpatialPoint) (hy : y ∈ U) : ContinuousAt b y ∧ ContinuousAt q y :=
    ⟨((FixedProfileJet.offset_differentiable scale hs (t y)).continuousAt.comp
      (htc.contDiffAt (ho.mem_nhds hy)).continuousAt),(c.profileSlopeSquareInChart_contDiffAt data (hu hy)
        (hf.contDiffAt (ho.mem_nhds hy))).continuousAt⟩
  have hden (y : SpatialPoint) (hy : y ∈ U) : 0 < b y+q y := add_pos_of_pos_of_nonneg (hb y) (hq y hy)
  constructor
  · intro y hy
    exact ((bq y hy).1.div ((bq y hy).1.add (bq y hy).2) (hden y hy).ne').continuousWithinAt
  intro i j y hy
  let g := c.metricInCoordinates data
  let v := fun x i => jetGradient g x (fderiv ℝ f x) i
  have hinv := (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (hu hy))
    (c.metricInCoordinates_posDef data (hu hy)).det_pos.ne').continuousAt
  have hc : ContinuousAt (fun x => (g x)⁻¹ i j) y :=
    continuousAt_pi.mp (continuousAt_pi.mp hinv i) j
  have hv (k : SpatialIndex) : ContinuousAt (fun x => v x k) y :=
    (FixedProfileJet.chart_raised_gradient_regular c data f y (hu hy) (hf.contDiffAt (ho.mem_nhds hy)) k).continuousAt
  have heq : (fun x => FixedProfileJet.chartHeightAxial c data scale hs Z f x i j) =ᶠ[𝓝 y]
      (fun x => (g x)⁻¹ i j-(b x+q x)⁻¹*v x i*v x j) := by
    filter_upwards [ho.mem_nhds hy] with x hx
    dsimp only [FixedProfileJet.chartHeightAxial]
    rw [FixedProfileJet.inv_offset_add scale hs _ _ (hq x hx)]
  exact ((hc.sub (((((bq y hy).1.add (bq y hy).2).inv₀ (hden y hy).ne').mul (hv i)).mul (hv j))).congr_of_eventuallyEq heq).continuousWithinAt

private theorem linear_residual_bound {G H : CovariantTensor} {χ e σ : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1/2) (hG : ‖Elliptic.matrixCLM G-1‖ ≤ e)
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) (hσ : 0 ≤ σ)
    (p v : SpatialPoint) (hp : 1/2 ≤ ‖p‖) :
    let x := p+σ • v
    let h := Real.sqrt (∑ i : SpatialIndex, ∑ j : SpatialIndex, H i j^2)
    |matrixContraction (metricAxialPrincipal G χ x-axialPrincipalMatrix χ (normalize p)) H| ≤
      27*e*(1+h^2)+24*σ*(‖v‖^2+h^2) := by
  intro x h
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hh₂ : h^2 = ∑ i : SpatialIndex, ∑ j : SpatialIndex, H i j^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let m := matrixContraction (metricAxialPrincipal G χ x-axialPrincipalMatrix χ (normalize x)) H
  let a := matrixContraction (axialPrincipalMatrix χ (normalize x)-axialPrincipalMatrix χ (normalize p)) H
  let D := ‖normalize x-normalize p‖
  have hD : 0 ≤ D := norm_nonneg _
  have hd := (axis_direction_affine_perturbation p v (normalize x) σ (1/2) hσ (by norm_num) hp
    (norm_normalize_le_one _) (norm_smul_normalize x)).2
  have hd' : D ≤ 4*σ*‖v‖ := by simpa only [show (2:ℝ)/(1/2)=4 by norm_num] using hd
  have hm := metric_axial_contraction_difference_sq_le G χ hχ hχ' x e he he' hG H
  have ha := axial_principal_contraction_error_sq_le χ hχ hχ' (normalize x) (normalize p)
    (norm_normalize_le_one _) (norm_normalize_le_one _) H
  rw [←hh₂] at hm ha
  have hm' : |m| ≤ 27*e*h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by
    rw [sq_abs]; change m^2 ≤ _; change m^2 ≤ _ at hm; nlinarith only [hm])
  have ha' : |a| ≤ 6*D*h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by
    rw [sq_abs]; change a^2 ≤ _; change a^2 ≤ 36*D^2*h^2 at ha; nlinarith only [ha])
  have hid : matrixContraction (metricAxialPrincipal G χ x-axialPrincipalMatrix χ (normalize p)) H = m+a := by
    simp only [m,a,matrixContraction,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]; ring
  rw [hid]
  apply (abs_add_le _ _).trans
  apply (add_le_add hm' ha').trans
  have h1 : h ≤ 1+h^2 := by nlinarith only [sq_nonneg (h-1)]
  have h2 : ‖v‖*h ≤ ‖v‖^2+h^2 := by nlinarith only [sq_nonneg (‖v‖-h),sq_nonneg h,sq_nonneg ‖v‖]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 27*e by positivity),
    mul_le_mul_of_nonneg_right hd' hh,mul_le_mul_of_nonneg_left h2 hσ]

/-- From value flatness and a source bounded at the same amplitude scale, actual elliptic
profiles have uniformly bounded normalized gradient and Hessian energies. Their fixed-axis
residual tends to zero in L¹ with metric distortion and affine amplitude. -/
theorem normalized_chart_freezing_from_values (center : SpatialPoint) {r R ℓ S : ℝ}
    (hr : 0 ≤ r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) :
    ∃ H ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiff ℝ ∞ f → 1/2 ≤ ‖p‖ → 0<σ → 0≤e → e≤ℓ/54 →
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
      ∀ {T β : ℝ}, 0<T → 0<β → MemLp res 2 (volume.restrict I) ∧
        (∫ y in I, res y^2) ≤ 1458*e^2*H+1152*σ^2*T^2*D+
          288/T^β*(∫ y in I, hessianMagnitude w y^(2+β)) := by
  let d := 1-ℓ/2
  have hd : 0 ≤ d := by dsimp only [d]; linarith only [hℓ₁]
  have hd' : d < 1 := by dsimp only [d]; linarith only [hℓ]
  obtain ⟨C,hC,hHess⟩ := exists_cordes_hessian_energy_from_value_bound 3 d (by norm_num) hd hd'
  obtain ⟨D,hD,hGrad⟩ := exists_cordes_gradient_energy_from_value_bound 3 d (by norm_num) hd hd'
    center r R 1 S hr hrR (by norm_num) hS
  let H := C*volume.real (closedBall center R)*(S^2+1^2/(R-r)^4)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨H,hH,D,hD,?_⟩
  intro c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ O I χ w v B s res
    hmetric hlow hflat hsBd htrace
  let A : TensorField := FixedProfileJet.chartHeightAxial c data scale hs Z f
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  have hw : ContDiff ℝ ∞ w := normalizedAffineError_smooth _ hf _ _ _
  obtain ⟨hχ,hA⟩ := chart_axial_continuous c data scale hs ho hu hZ (hf.of_le (by norm_num)).contDiffOn
  have hA₁ (i j : SpatialIndex) : ContinuousOn (fun y => A y i j) O := (hA i j).mono hOU
  let A' : TensorField := fun y i j => O.indicator (fun x => A x i j) y
  have hAe (y : SpatialPoint) (hy : y ∈ O) : A' y = A y := by ext i j; exact indicator_of_mem hy _
  have hAm (i j : SpatialIndex) : AEStronglyMeasurable (fun y => A' y i j) volume :=
    (aestronglyMeasurable_indicator_iff isClosed_closedBall.measurableSet).mpr
      ((hA₁ i j).aestronglyMeasurable isClosed_closedBall.measurableSet)
  have hclass (y : SpatialPoint) (hy : y ∈ O) : principalValue A w y=s y := by
    have hsrc := chart_principal_eq_ordinary_source c data scale τ a hs Z f K (hu (hOU hy))
      ((hf.of_le (by norm_num)).contDiffAt) (htrace y hy)
    exact (normalizedAffineError_principal A f hf p b σ y).trans (congrArg (σ⁻¹ * ·) hsrc)
  have hclass' (y : SpatialPoint) (hy : y ∈ O) : principalValue A' w y=s y := by
    simpa only [principalValue,hAe y hy] using hclass y hy
  have hsc : ContinuousOn s O := (principal_continuous hw hA₁).congr (fun y hy => (hclass y hy).symm)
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
  have hHess' := hHess A' w s center r R 1 S hr hrR (by norm_num) hS hw hAm hsc hf' hsBd hdef hentries hclass'
  have hGrad' := hGrad A' w s hw hAm hsc hf' hsBd hdef hentries hclass'
  refine ⟨hHess',hGrad',?_⟩
  have hB (i j : SpatialIndex) : ContinuousOn (fun y => B y i j) O := by
    have hch : ContinuousOn χ O := hχ.mono hOU
    change ContinuousOn (fun y => (1:CovariantTensor) i j-(1-χ y)*(normalize v i * normalize v j)) O
    exact continuousOn_const.sub ((continuousOn_const.sub hch).mul continuousOn_const)
  have hres : ContinuousOn res I := ((principal_continuous hw hB).sub hsc).mono hIO
  refine ⟨hres.integrableOn_compact (isCompact_closedBall _ _),?_⟩
  have hhc : Continuous (hessianSquare w) := by
    have h := (continuousOn_univ.mp (continuousOn_frobeniusHessian w univ (fun _ _ => hw.contDiffAt))).norm.pow 2
    change Continuous (fun y => ‖frobeniusHessian w y‖^2) at h
    simpa only [norm_frobeniusHessian_sq] using h
  have hgrc : Continuous (gradient w) := (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (hw.continuous_fderiv (by simp))
  have hgc : Continuous (fun y => ‖gradient w y‖^2) := hgrc.norm.pow 2
  have hHi := hhc.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall center r)
  have hGi := hgc.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall center r)
  let _ : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr (isCompact_closedBall center r).measure_ne_top
  have hi₁ : IntegrableOn (fun y => 1+hessianSquare w y) I := (integrable_const 1).add hHi
  have hi₂ : IntegrableOn (fun y => ‖gradient w y‖^2+hessianSquare w y) I := hGi.add hHi
  have hpt (y : SpatialPoint) (hy : y ∈ I) : |res y| ≤ 27*e*(1+hessianSquare w y)+24*σ*(‖gradient w y‖^2+hessianSquare w y) := by
    let F : CovariantTensor := fun i j => partialD i (partialD j w) y
    obtain ⟨hc,hc',hax⟩ := chart_axial_factorization c data scale hs Z f y (hu (hOU (hIO hy)))
    have hrec := normalizedAffineError_gradient_reconstruction f (hf.differentiable (by simp)) p b hσ.ne' y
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
  intro T β hT hβ
  have hmc : Continuous (hessianMagnitude w) := hhc.sqrt
  have hmp : Continuous (fun y => hessianMagnitude w y^(2+β)) := hmc.rpow_const (fun _ => Or.inr (by positivity))
  obtain ⟨hm,hfixed⟩ := chart_fixed_axis_residual c data scale τ a hs Z f K
    (O:=I) isClosed_closedBall.measurableSet ((hIO.trans hOU).trans hu) hf p b hσ he
    (by linarith only [heℓ,hℓ₁]) hT hβ hp (fun y hy => hmetric y (hIO hy)) (fun y hy => htrace y (hIO hy))
    (hres.aestronglyMeasurable isClosed_closedBall.measurableSet)
    ((hmc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)) hGi
    (hmp.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  simp only [hessian_magnitude_square] at hfixed
  exact ⟨hm,hfixed.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hHess' (by positivity))
    (mul_le_mul_of_nonneg_left hGrad' (by positivity))) le_rfl)⟩

/-- A bounded higher moment with any positive gain yields a common L² freezing tolerance. -/
theorem tolerances_for_squared_residual {H D M β ξ : ℝ}
    (hH : 0≤H) (hD : 0≤D) (hM : 0≤M) (hβ : 0<β) (hξ : 0<ξ) :
    ∃ T > (0:ℝ), ∃ δ > (0:ℝ), ∀ e σ : ℝ, 0≤e → e≤δ → 0≤σ → σ≤δ →
      1458*e^2*H+1152*σ^2*T^2*D+288/T^β*M ≤ ξ := by
  let W := 1+864*(M+1)/ξ
  have hW : 0 < W := by dsimp only [W]; positivity
  let T := W^(β⁻¹)
  have hT : 0<T := Real.rpow_pos_of_pos hW _
  have ht : T^β=W := Real.rpow_inv_rpow hW.le hβ.ne'
  have htail : 288/T^β*M ≤ ξ/3 := by
    rw [ht,div_mul_eq_mul_div,div_le_iff₀ hW]
    have hf : W*ξ = ξ+864*(M+1) := by dsimp only [W]; field_simp [hξ.ne']
    nlinarith only [hf,hξ,hM]
  let C := 1458*H+1152*T^2*D+1
  have hc : 0<C := by dsimp only [C]; positivity
  let δ := min 1 (ξ/(2*C))
  have hd : 0<δ := lt_min one_pos (div_pos hξ (by positivity))
  have hd' : δ ≤ 1 := min_le_left _ _
  have hdC : δ*(2*C) ≤ ξ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨T,hT,δ,hd,?_⟩
  intro e σ he heδ hσ hσδ
  have he' : e^2 ≤ δ := (by nlinarith only [mul_nonneg he (sub_nonneg.mpr (heδ.trans hd')),heδ])
  have hs' : σ^2 ≤ δ := (by nlinarith only [mul_nonneg hσ (sub_nonneg.mpr (hσδ.trans hd')),hσδ])
  dsimp only [C] at hdC
  nlinarith only [hξ,htail,hdC,hd,mul_le_mul_of_nonneg_right he' hH,
    mul_le_mul_of_nonneg_right hs' (mul_nonneg (sq_nonneg T) hD)]

end JSPPenrose.FixedAxisFreezing
