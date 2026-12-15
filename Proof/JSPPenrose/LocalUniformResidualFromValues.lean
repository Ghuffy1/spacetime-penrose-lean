module

public import JSPPenrose.LocalChartMomentFromValues
public import ChartFreezing
import all ChartFreezing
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

private theorem local_chart_fixed_axis_residual (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
    {O : Set SpatialPoint} (hO : MeasurableSet O) (hU : O ⊆ c.chart.target)
    {domain : Set SpatialPoint} (hdomain : IsOpen domain) (hOdom : O ⊆ domain) (hf : ContDiffOn ℝ 2 f domain) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ) {σ e T β : ℝ}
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
  have hp' : 1/2 ≤ ‖v‖ := by simpa only [v,LinearIsometryEquiv.norm_map] using hp
  have hpt (y : SpatialPoint) (hy : y ∈ O) : R y^2 ≤ U y := by
    let G := (c.metricInCoordinates data y)⁻¹
    let χ := axialCoefficient c data scale hs Z f y
    let H : CovariantTensor := fun i j => partialD i (partialD j w) y
    obtain ⟨hχ,hχ',hA⟩ := chart_axial_factorization c data scale hs Z f y (hU hy)
    have hsrc := chart_principal_eq_ordinary_source c data scale τ a hs Z f K (hU hy)
      (hf.contDiffAt (hdomain.mem_nhds (hOdom hy))) (htrace y hy)
    have hn := normalized_principal_at (FixedProfileJet.chartHeightAxial c data scale hs Z f) hdomain hf (hOdom hy) p b σ
    have hrec := normalized_gradient_at ((hf.contDiffAt (hdomain.mem_nhds (hOdom hy))).differentiableAt (by norm_num)) p b hσ.ne'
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

theorem local_chart_uniform_squared_residual_from_values (center : SpatialPoint) {r R ℓ S : ℝ}
    (hr : 0 ≤ r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) {ξ : ℝ} (hξ : 0<ξ) :
    ∃ tolerance > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U → 1/2 ≤ ‖p‖ → 0<σ → 0≤e → e≤ℓ/54 → e≤tolerance → σ≤tolerance →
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
      MemLp res 2 (volume.restrict I) ∧ (∫ y in I, res y^2) ≤ ξ := by
  obtain ⟨H,hH,D,hD,hfreeze⟩ := local_chart_freezing_from_values (M:=M) center hr hrR hℓ hℓ₁ hS
  obtain ⟨β,hβ,N,hN,hmoment⟩ := local_chart_hessian_moment_from_values (M:=M) center hr hrR hℓ hℓ₁ hS
  obtain ⟨T,hT,tolerance,htol,ht⟩ := tolerances_for_squared_residual hH hD hN hβ hξ
  refine ⟨tolerance,htol,?_⟩
  intro c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ heTol hσTol
    O I χ w v B s res hmetric hlow hflat hsBd htrace
  have hm := hmoment c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ hmetric hlow hflat hsBd htrace
  obtain ⟨hHess,hGrad,hres,_,_,_⟩ := hfreeze c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ
    hmetric hlow hflat hsBd htrace
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  have hIU := hIO.trans hOU
  have hw : ContDiffOn ℝ 2 w U := contDiffOn_const.mul (hf.sub (p.contDiff.contDiffOn.add contDiffOn_const))
  have hHC := ((GradientAffine.hessianSquare_continuousOn ho hw).mono hIU)
  have hgc : ContinuousOn (fun x => ‖gradient w x‖^2) I := by
    simp only [gradient,LinearIsometryEquiv.norm_map]
    exact (((hw.continuousOn_fderiv_of_isOpen ho (by norm_num)).mono hIU).norm.pow 2)
  have hmc : ContinuousOn (hessianMagnitude w) I := hHC.sqrt
  have hmp : ContinuousOn (fun y => hessianMagnitude w y^(2+β)) I := hmc.rpow_const (fun _ _ => Or.inr (by positivity))
  obtain ⟨hmem,hupper⟩ := local_chart_fixed_axis_residual c data scale τ a hs Z f K
    (O:=I) isClosed_closedBall.measurableSet (hIU.trans hu) ho hIU hf p b hσ he
    (by linarith only [heℓ,hℓ₁]) hT hβ hp (fun y hy => hmetric y (hIO hy)) (fun y hy => htrace y (hIO hy))
    hres.aestronglyMeasurable ((hmc.pow 2).integrableOn_compact (isCompact_closedBall _ _))
    (hgc.integrableOn_compact (isCompact_closedBall _ _)) (hmp.integrableOn_compact (isCompact_closedBall _ _))
  simp only [hessian_magnitude_square] at hupper
  refine ⟨hmem,hupper.trans ?_⟩
  apply le_trans _ (ht e σ he heTol hσ.le hσTol)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hHess (by positivity))
    (mul_le_mul_of_nonneg_left hGrad (by positivity))) (mul_le_mul_of_nonneg_left hm (by positivity))

end JSPPenrose.FixedAxisFreezing
