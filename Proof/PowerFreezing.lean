module

public import Freezing.FromValues
import all Freezing.Axis
import all Freezing.FromValues

@[expose] public section

noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity SmoothCoordinateChart CoupledWarp
open scoped Topology ContDiff ENNReal RealInnerProductSpace Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem interpolate_at_level {x T θ : ℝ} (hx : 0≤x) (hT : 0<T) (hθ : 0<θ) (hθ' : θ<1) :
    x^(1+θ) ≤ T^θ*x + (1/T^(1-θ))*x^2 := by
  by_cases hz : x=0
  · simp [hz,Real.zero_rpow (by linarith only [hθ] : (1:ℝ)+θ ≠ 0)]
  have hx' := lt_of_le_of_ne hx (Ne.symm hz)
  by_cases hxt : x≤T
  · rw [Real.rpow_add hx',Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxt hθ.le) hx).trans (by
      have h := mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤1) (Real.rpow_nonneg hT.le (1-θ))) (sq_nonneg x)
      linarith only [h])
  · have hxt' : T^(1-θ) ≤ x^(1-θ) := Real.rpow_le_rpow hT.le (le_of_not_ge hxt) (by linarith)
    have hpow : x^(1+θ)*x^(1-θ)=x^2 := by rw [←Real.rpow_add hx',show 1+θ+(1-θ)=2 by ring,Real.rpow_two]
    have hu : x^(1+θ) ≤ x^2/T^(1-θ) := (le_div_iff₀ (Real.rpow_pos_of_pos hT _)).mpr
      ((mul_le_mul_of_nonneg_left hxt' (Real.rpow_nonneg hx _)).trans_eq hpow)
    have hh := mul_nonneg (Real.rpow_nonneg hT.le θ) hx
    rw [show 1/T^(1-θ)*x^2=x^2/T^(1-θ) by ring]
    linarith only [hu,hh]

private theorem chart_square_bound (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
    (p : SpatialPoint →L[ℝ] ℝ) (b σ : ℝ) (hf : ContDiff ℝ ∞ f) {y : SpatialPoint}
    (hy : y ∈ c.chart.target) (hg : ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ 1/2)
    (htrace : FixedProfileJet.ChartTraceEquation c data scale τ a hs Z f K y) :
    let w := normalizedAffineError f p b σ
    let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
    let B := fun x => axialPrincipalMatrix (axialCoefficient c data scale hs Z f x) (normalize v)
    let s := σ⁻¹*ordinarySource c data scale τ a hs Z f K y
    (principalValue B w y-s)^2 ≤ 1800*hessianSquare w y := by
  intro w v B s
  let A : TensorField := FixedProfileJet.chartHeightAxial c data scale hs Z f
  let G := (c.metricInCoordinates data y)⁻¹
  let χ := axialCoefficient c data scale hs Z f y
  let x := gradient f y
  let H : CovariantTensor := fun i j => partialD i (partialD j w) y
  let D := ‖normalize x-normalize v‖
  have hD : D≤2 := (norm_sub_le _ _).trans (by linarith only [norm_normalize_le_one x,norm_normalize_le_one v])
  have henergy : 0≤hessianSquare w y := hessianSquare_nonnegative _ _
  have hb := chart_principal_eq_ordinary_source c data scale τ a hs Z f K hy ((hf.of_le (by norm_num)).contDiffAt) htrace
  have heq : principalValue A w y = s := (normalizedAffineError_principal A f hf p b σ y).trans (congrArg (σ⁻¹ * ·) hb)
  obtain ⟨hc,hc',hax⟩ := chart_axial_factorization c data scale hs Z f y hy
  let flat := matrixContraction (B y) H
  let moving := matrixContraction (axialPrincipalMatrix χ (normalize x)) H
  let actual := matrixContraction (metricAxialPrincipal G χ x) H
  have hdiff : principalValue B w y-s=actual-flat := by
    rw [←heq]
    dsimp only [actual,flat,x,G,χ]
    rw [←hax]
    change -matrixContraction (B y) H- -matrixContraction (A y) H = _
    ring
  have hm := metric_axial_contraction_difference_sq_le G χ hc.le hc' x (1/2) (by norm_num) (by norm_num) hg H
  have ha := axial_principal_contraction_error_sq_le χ hc.le hc' (normalize x) (normalize v)
    (norm_normalize_le_one _) (norm_normalize_le_one _) H
  rw [contraction_sub] at hm ha
  change (actual-moving)^2 ≤ 729*(1/2:ℝ)^2*hessianSquare w y at hm
  change (moving-flat)^2 ≤ 36*D^2*hessianSquare w y at ha
  have hd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hD 2) henergy
  change D^2*hessianSquare w y ≤ 2^2*hessianSquare w y at hd
  rw [hdiff]
  nlinarith only [hm,ha,hd,henergy,sq_nonneg (actual-2*moving+flat)]

/-- Every subquadratic norm of the frozen-axis residual is small at an affine approximation.
Thresholds are chosen before the profile, without any higher Hessian moment. -/
theorem subquadratic_freezing_from_values (center : SpatialPoint) {r R ℓ S θ ξ : ℝ}
    (hr : 0≤r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) (hθ : 0<θ) (hθ' : θ<1) (hξ : 0<ξ) :
    ∃ δ > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiff ℝ ∞ f → 1/2 ≤ ‖p‖ → 0<σ → σ≤δ →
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
  obtain ⟨H,hH,D,hD,hvalues⟩ := normalized_chart_freezing_from_values (M:=M) center hr hrR hℓ hℓ₁ hS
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
  obtain ⟨hHE,_,hri,hsmall,hfixed⟩ := hvalues c data scale τ a hs Z f K U p b σ δ ho hu hOU hZ hf hp hσ hd.le hde
    hmetric hlow hflat hsBd htrace
  have h1 : (∫ y in I, |res y|) ≤ δ*K₀ := by
    apply hsmall.trans
    dsimp only [K₀]
    nlinarith only [mul_le_mul_of_nonneg_right hσδ (add_nonneg hD hH)]
  obtain ⟨h2mem,_⟩ := hfixed (T:=1) (β:=1) (by norm_num) (by norm_num)
  have h2i : IntegrableOn (fun y => res y^2) I := (memLp_two_iff_integrable_sq h2mem.aestronglyMeasurable).mp h2mem
  have hw : ContDiff ℝ ∞ w := normalizedAffineError_smooth _ hf _ _ _
  have hhc : Continuous (hessianSquare w) := by
    have h := (continuousOn_univ.mp (continuousOn_frobeniusHessian w univ (fun _ _ => hw.contDiffAt))).norm.pow 2
    change Continuous (fun y => ‖frobeniusHessian w y‖^2) at h
    simpa only [norm_frobeniusHessian_sq] using h
  have heH := hhc.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall center r)
  have h2 : (∫ y in I, res y^2) ≤ C := by
    have hc := setIntegral_mono_on h2i (heH.const_mul 1800) isClosed_closedBall.measurableSet
      (fun y hy => chart_square_bound c data scale τ a hs Z f K p b σ hf (hu (hOU (hIO hy)))
        ((hmetric y (hIO hy)).trans (by linarith only [hde,hℓ₁])) (htrace y (hIO hy)))
    rw [integral_const_mul] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left hHE (by norm_num))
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
