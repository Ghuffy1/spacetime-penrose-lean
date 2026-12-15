module

public import JSPPenrose.LocalC2HigherMoment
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

private theorem raw_truncated_residual (G : TensorField) (χ f : SpatialPoint → ℝ)
    {O U : Set SpatialPoint} (hO : MeasurableSet O) (ho : IsOpen U) (hOU : O ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ) {σ e T β : ℝ}
    (hσ : 0 < σ) (he : 0 ≤ e) (he' : e ≤ 1/2) (hT : 0 < T) (hβ : 0 < β)
    (hp : 1/2 ≤ ‖p‖) (hginv : ∀ y ∈ O, ‖Elliptic.matrixCLM (G y) - 1‖ ≤ e)
    (hχ : ∀ y ∈ O, 0 ≤ χ y ∧ χ y ≤ 1) :
    let A := fun y => metricAxialPrincipal (G y) (χ y) (gradient f y)
    let w := normalizedAffineError f p b σ
    let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
    let B := fun y => axialPrincipalMatrix (χ y) (normalize v)
    let R := fun y => principalValue B w y - σ⁻¹*principalValue A f y
    ∀ (hR : AEStronglyMeasurable R (volume.restrict O)),
      IntegrableOn (fun y => hessianMagnitude w y ^ 2) O →
      IntegrableOn (fun y => ‖gradient w y‖ ^ 2) O →
      IntegrableOn (fun y => hessianMagnitude w y ^ (2+β)) O →
      MemLp R 2 (volume.restrict O) ∧
      (∫ y in O, R y^2) ≤ 1458*e^2*(∫ y in O, hessianMagnitude w y^2) +
        1152*σ^2*T^2*(∫ y in O, ‖gradient w y‖^2) +
        288/T^β*(∫ y in O, hessianMagnitude w y^(2+β)) := by
  intro A w v B R hR hi hg hm
  let U := fun y => 1458*e^2*hessianMagnitude w y^2+1152*σ^2*T^2*‖gradient w y‖^2+
    288/T^β*hessianMagnitude w y^(2+β)
  have hU₁ := hi.const_mul (1458*e^2)
  have hU₂ := hg.const_mul (1152*σ^2*T^2)
  have hU₃ := hm.const_mul (288/T^β)
  have hUi : IntegrableOn U O := (hU₁.add hU₂).add hU₃
  have hp' : 1/2 ≤ ‖v‖ := by simpa only [v,LinearIsometryEquiv.norm_map] using hp
  have hpt (y : SpatialPoint) (hy : y ∈ O) : R y^2 ≤ U y := by
    let H : CovariantTensor := fun i j => partialD i (partialD j w) y
    have hn := normalized_principal_at A ho hf (hOU hy) p b σ
    have hrec := normalized_gradient_at ((hf.contDiffAt (ho.mem_nhds (hOU hy))).differentiableAt (by norm_num)) p b hσ.ne'
    have hdiff : R y = matrixContraction (metricAxialPrincipal (G y) (χ y) (gradient f y)-B y) H := by
      change principalValue B w y-σ⁻¹*principalValue A f y=_
      rw [←hn,contraction_sub]
      change -matrixContraction (B y) H- -matrixContraction _ H = _
      ring
    rw [hdiff,hrec]
    exact truncated_axial_residual he he' (hginv y hy) (hχ y hy).1 (hχ y hy).2 hσ.le hT hβ v (gradient w y) hp'
  have hRi : IntegrableOn (fun y => R y^2) O := hUi.mono' (hR.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable <|
    (ae_restrict_mem hO).mono fun y hy => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (R y))] using hpt y hy
  refine ⟨(memLp_two_iff_integrable_sq hR).mpr hRi,?_⟩
  have hh := setIntegral_mono_on hRi hUi hO hpt
  change _ ≤ ∫ y in O, 1458*e^2*hessianMagnitude w y^2+1152*σ^2*T^2*‖gradient w y‖^2+
    288/T^β*hessianMagnitude w y^(2+β) at hh
  have h12 : IntegrableOn (fun y => 1458*e^2*hessianMagnitude w y^2+1152*σ^2*T^2*‖gradient w y‖^2) O := hU₁.add hU₂
  rwa [integral_add h12 hU₃,integral_add hU₁ hU₂,
    integral_const_mul,integral_const_mul,integral_const_mul] at hh

/-- Entry-continuous metric-axial equations give uniformly small normalized
fixed-axis residuals on nested balls, with a gradient budget chosen before tolerance. -/
theorem raw_axial_residual_from_values (center : SpatialPoint) {r R ℓ S : ℝ}
    (hr : 0≤r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) :
    ∃ D ≥ (0:ℝ), ∀ ξ : ℝ, 0<ξ → ∃ tol > (0:ℝ),
    ∀ (G : TensorField) (χ f : SpatialPoint → ℝ) (U : Set SpatialPoint)
      (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
      IsOpen U → closedBall center R ⊆ U → ContDiffOn ℝ 2 f U →
      (∀ i j, ContinuousOn (fun y => G y i j) U) → ContinuousOn χ U →
      (∀ i j, ContinuousOn (fun y => metricAxialPrincipal (G y) (χ y) (gradient f y) i j) U) →
      1/2≤‖p‖ → 0<σ → 0≤e → e≤ℓ/54 → e≤tol → σ≤tol →
      let O := closedBall center R
      let I := closedBall center r
      let A := fun y => metricAxialPrincipal (G y) (χ y) (gradient f y)
      let w := normalizedAffineError f p b σ
      let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
      let B := fun y => axialPrincipalMatrix (χ y) (normalize v)
      let s := fun y => σ⁻¹*principalValue A f y
      let res := fun y => principalValue B w y-s y
      (∀ y∈O, ‖Elliptic.matrixCLM (G y)-1‖ ≤ e) →
      (∀ y∈O, ℓ≤χ y ∧ χ y≤1) → (∀ y∈O, |f y-(p y+b)|≤σ) →
      (∀ y∈O, |principalValue A f y|≤σ*S) →
      (∫ y in I, ‖gradient w y‖^2)≤D ∧ MemLp res 2 (volume.restrict I) ∧ (∫ y in I, res y^2)≤ξ := by
  let d := 1-ℓ/2
  have hd : 0 ≤ d := by dsimp only [d]; linarith only [hℓ₁]
  have hd' : d < 1 := by dsimp only [d]; linarith only [hℓ]
  obtain ⟨H,hH,D,hD,henergy⟩ := local_cordes_energies 3 d (by norm_num) hd hd' center
    (amplitude:=1) (sourceBound:=S) hr hrR (by norm_num) hS
  obtain ⟨β,hβ,N,hN,hm⟩ := local_cordes_higher_moment 3 d (by norm_num) hd hd' center
    (amplitude:=1) (sourceBound:=S) hr hrR (by norm_num) hS
  refine ⟨D,hD,?_⟩
  intro ξ hξ
  obtain ⟨T,hT,tol,htol,ht⟩ := tolerances_for_squared_residual hH hD hN hβ hξ
  refine ⟨tol,htol,?_⟩
  intro G χ f U p b σ e ho hOU hf _ hχc hA hp hσ he heℓ het hσt O I A w v B s res hmetric hrange hflat hsrc
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  have hIU := hIO.trans hOU
  have hw : ContDiffOn ℝ 2 w U := contDiffOn_const.mul (hf.sub (p.contDiff.contDiffOn.add contDiffOn_const))
  have hA₁ (i j : SpatialIndex) : ContinuousOn (fun y => A y i j) O := (hA i j).mono hOU
  let A' : TensorField := fun y i j => O.indicator (fun x => A x i j) y
  have hAe (y : SpatialPoint) (hy : y ∈ O) : A' y = A y := by ext i j; exact indicator_of_mem hy _
  have hAm (i j : SpatialIndex) : AEStronglyMeasurable (fun y => A' y i j) volume :=
    (aestronglyMeasurable_indicator_iff isClosed_closedBall.measurableSet).mpr
      ((hA₁ i j).aestronglyMeasurable isClosed_closedBall.measurableSet)
  have hclass (y) (hy : y ∈ O) : principalValue A w y = s y := normalized_principal_at A ho hf (hOU hy) p b σ
  have hclass' (y) (hy : y ∈ O) : principalValue A' w y = s y := by
    simpa only [principalValue,hAe y hy] using hclass y hy
  have hsc : ContinuousOn s O := (principal_continuous_local ho hw hOU hA₁).congr (fun y hy => (hclass y hy).symm)
  have hsBd (y) (hy : y∈O) : |s y|≤S := by
    change |σ⁻¹*principalValue A f y|≤S
    rw [abs_mul,abs_of_pos (inv_pos.mpr hσ)]
    exact (mul_le_mul_of_nonneg_left (hsrc y hy) (inv_pos.mpr hσ).le).trans_eq
      (by rw [←mul_assoc,inv_mul_cancel₀ hσ.ne',one_mul])
  have hf' (y) (hy : y ∈ O) : |w y|≤1 := normalizedAffineError_value_bound f p b hσ y (hflat y hy)
  have hdef (y : SpatialPoint) (hy : y ∈ O) : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (A' y i j - (1:CovariantTensor) i j)^2) ≤ d^2 := by
    rw [hAe y hy]
    exact metric_axial_cordes_defect_le (G y) (χ y) ℓ hℓ (hrange y hy).1 (hrange y hy).2 (gradient f y) e he heℓ (hmetric y hy)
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
  obtain ⟨hHess,hGrad⟩ := henergy A' w U ho hOU hw hAm hAc' hf' (fun y hy => (hclass' y hy).symm ▸ hsBd y hy) hdef hentries
  have hM := hm A' w U ho hOU hw hAm hAc' hf' (fun y hy => (hclass' y hy).symm ▸ hsBd y hy) hdef hentries
  have hnorm (y : SpatialPoint) : hessianMagnitude w y = ‖frobeniusHessian w y‖ := by
    rw [hessianMagnitude, ←norm_frobeniusHessian_sq, Real.sqrt_sq (norm_nonneg _)]
  have hmoment : (∫ y in I, hessianMagnitude w y^(2+β))≤N := by simpa only [hnorm] using hM
  have hB (i j : SpatialIndex) : ContinuousOn (fun y => B y i j) O := by
    change ContinuousOn (fun y => (1:CovariantTensor) i j-(1-χ y)*(normalize v i * normalize v j)) O
    exact continuousOn_const.sub ((continuousOn_const.sub (hχc.mono hOU)).mul continuousOn_const)
  have hres : ContinuousOn res I := ((principal_continuous_local ho hw hOU hB).sub hsc).mono hIO
  have hHC := ((GradientAffine.hessianSquare_continuousOn ho hw).mono hIU)
  have hgc : ContinuousOn (fun x => ‖gradient w x‖^2) I := by
    simp only [gradient,LinearIsometryEquiv.norm_map]
    exact (((hw.continuousOn_fderiv_of_isOpen ho (by norm_num)).mono hIU).norm.pow 2)
  have hmc : ContinuousOn (hessianMagnitude w) I := hHC.sqrt
  have hmp : ContinuousOn (fun y => hessianMagnitude w y^(2+β)) I := hmc.rpow_const (fun _ _ => Or.inr (by positivity))
  obtain ⟨hmem,hupper⟩ := raw_truncated_residual G χ f (O:=I) isClosed_closedBall.measurableSet ho hIU hf
    p b hσ he (by linarith only [heℓ,hℓ₁]) hT hβ hp (fun y hy => hmetric y (hIO hy))
    (fun y hy => ⟨hℓ.le.trans (hrange y (hIO hy)).1,(hrange y (hIO hy)).2⟩)
    (hres.aestronglyMeasurable isClosed_closedBall.measurableSet) ((hmc.pow 2).integrableOn_compact (isCompact_closedBall _ _))
    (hgc.integrableOn_compact (isCompact_closedBall _ _)) (hmp.integrableOn_compact (isCompact_closedBall _ _))
  simp only [hessian_magnitude_square] at hupper
  refine ⟨hGrad,hmem,hupper.trans ?_⟩
  apply le_trans _ (ht e σ he het hσ.le hσt)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hHess (by positivity))
    (mul_le_mul_of_nonneg_left hGrad (by positivity))) (mul_le_mul_of_nonneg_left hmoment (by positivity))

end JSPPenrose.FixedAxisFreezing
