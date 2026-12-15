module

public import ProfileEstimates.InteriorProfileEquations
public import ProfileEstimates.TensorPerturbation
public import JSPPenrose.AxialHessianCoercivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates SmoothCoordinateChart Matrix MeasureTheory Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Right side of the unweighted axial Hessian equation. The scalar field Z
enters through its value alone. -/
def chartNormalizedFirstForcing (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (K : TensorField) (y : SpatialPoint) : ℝ :=
  let t := c.profileHeightInChart data scale hs Z f y
  let l := profileLapse scale t
  let q := c.profileSlopeSquareInChart data f y
  (τ*f y-a*chartTensorTrace c data scale hs Z f K y) / (l/Real.sqrt (1+l^2*q))

private theorem axial_energy_flux_algebra (G H : CovariantTensor) (v : CartesianPoint)
    (T corr : ℝ) (k : SpatialIndex) (hH : ∀ i m, H i m = H m i) :
    (∑ i, (G i k-corr*v i*v k)*(∑ m, v m*H i m)) -
      (T-corr*(∑ i, ∑ m, v i*v m*H i m))*v k =
      (∑ i, ∑ m, v i*H i m*G m k)-T*v k := by
  simp only [Fin.sum_univ_three,hH 1 0,hH 2 0,hH 2 1]
  ring

private theorem chart_projected_trace_eq_forcing (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (K : TensorField)
    (y : SpatialPoint) (hy : y ∈ c.chart.target)
    (hfirst : ChartTraceEquation c data scale τ a hs Z f K y) :
    chartProjectedTrace c data scale hs Z f y = chartNormalizedFirstForcing c data scale τ a hs f Z K y := by
  let t := c.profileHeightInChart data scale hs Z f y
  let l := profileLapse scale t
  let q := c.profileSlopeSquareInChart data f y
  have hq := c.profileSlopeSquareInChart_nonneg data f hy
  have hl : 0 < l := profileLapse_pos _ _
  have hd : 0 < 1+l^2*q := by change 0 ≤ q at hq; positivity
  apply (eq_div_iff ((div_pos hl (Real.sqrt_pos.mpr hd)).ne')).mpr
  rw [mul_comm]
  exact hfirst

/-- The genuine weak divergence equation for the squared slope. The
coefficient may vary with Z. Neither the test identity nor its forcing
contains derivatives of that coefficient or of Z. -/
theorem slope_square_weak_equation_of_first_trace [T2Space M]
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hint : ∀ y ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint y)
    (scale τ a : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (hf : ContDiffOn ℝ 2 f U)
    (hfirst : ∀ y ∈ U, ChartTraceEquation c data scale τ a hs Z f K y)
    (test : SpatialPoint → ℝ) (ht : ContDiffOn ℝ 1 test U) (hc : HasCompactSupport test)
    (hts : tsupport test ⊆ U) :
    let q := c.profileSlopeSquareInChart data f
    let v := fun y => jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y)
    let A := chartHeightAxial c data scale hs Z f
    let G := chartNormalizedFirstForcing c data scale τ a hs f Z K
    (∑ k, ∫ y in U, c.volumeDensity data y *
      ((∑ i, A y i k*(partialDerivative i q y/2))-G y*v y k)*partialDerivative k test y) =
      ∫ y in U, -(c.bochnerDivergenceDensity data f y)*test y := by
  intro q v A G
  have heq := c.integral_weighted_bochnerFlux_eq_neg_divergence data hint ho hu hf
    (weight := fun _ => 1) contDiffOn_const ht hc hts
  have hconst (i : SpatialIndex) (x : SpatialPoint) : partialDerivative i (fun _ => 1) x = 0 := by
    simp [partialDerivative]
  simp only [one_mul,hconst,mul_zero,Finset.sum_const_zero,add_zero] at heq
  apply Eq.trans _ heq
  apply Finset.sum_congr rfl
  intro k _
  apply setIntegral_congr_fun ho.measurableSet
  intro y hy
  let g := c.metricInCoordinates data
  let H := jetHessian g y (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y)
  have hh (i m : SpatialIndex) : H i m = H m i := by
    have h := ((hf.contDiffAt (ho.mem_nhds hy)).isSymmSndFDerivAt (by norm_num)).eq (spatialDirection i) (spatialDirection m)
    simp only [H,jetHessian,h,g,c.coordinateChristoffel_symmetric data y _ i m]
  have hd (i : SpatialIndex) : partialDerivative i q y/2 = ∑ m, v y m*H i m := by
    have h := c.partialDerivative_profileSlopeSquareInChart data ho hu hf hy i
    change partialDerivative i q y = 2*∑ m, v y m*H i m at h
    rw [h]; ring
  have hG : chartProjectedTrace c data scale hs Z f y = G y :=
    chart_projected_trace_eq_forcing c data scale τ a hs f Z K y (hu hy) (hfirst y hy)
  dsimp only
  rw [← hG]
  simp only [hd]
  have hflux := axial_energy_flux_algebra ((g y)⁻¹) H (v y)
    (JSPPenrose.tensorTrace g (fun _ => H) y)
    ((profileSlope scale (c.profileHeightInChart data scale hs Z f y)+4)/
      normSquareResponse (profileLapse scale) (c.profileHeightInChart data scale hs Z f y) (q y) *
      ((profileLapse scale (c.profileHeightInChart data scale hs Z f y))^2/
        (1+(profileLapse scale (c.profileHeightInChart data scale hs Z f y))^2*q y))) k hh
  exact congrArg (fun z => c.volumeDensity data y*z*partialDerivative k test y) hflux

/-- The floor and scalar ceiling give lower bounds for both first-equation
coefficients, the axial eigenvalue and the weight on the first Hessian.
The constants are chosen before the finite jet, including its prescribed
scalar differential. -/
theorem uniform_first_trace_weights (scale floor ceiling : ℝ) (hs : 0 < scale) :
    ∃ c > (0 : ℝ), ∃ b₀ > (0 : ℝ), ∀ (g : CovariantTensor) (j : Input),
      floor ≤ height g scale hs j → j.1 ≤ ceiling →
      let χ := axialWeight (profileSlope scale (height g scale hs j)) (denominator g scale hs j)⁻¹
      c ≤ χ ∧ χ ≤ 1 ∧ b₀ ≤ fluxWeight g scale hs j := by
  let E := Real.exp (8*(ceiling-floor))
  let c := 4*E⁻¹/(4+scale)
  let b₀ := profileLapse scale floor/Real.sqrt E
  have hE : 0 < E := Real.exp_pos _
  have hc : 0 < c := div_pos (mul_pos (by norm_num) (inv_pos.mpr hE)) (by linarith)
  have hb₀ : 0 < b₀ := div_pos (profileLapse_pos _ _) (Real.sqrt_pos.mpr hE)
  refine ⟨c,hc,b₀,hb₀,?_⟩
  intro g j hf hB χ
  let t := height g scale hs j
  let D := denominator g scale hs j
  let d := D⁻¹
  let p := profileSlope scale t
  have hd : 0 < D := denominator_pos _ _ _ _
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (le_max_left _ _))
  have hlog := height_eq_residual g scale hs j
  change t+Real.log D/8=j.1 at hlog
  change floor ≤ t at hf
  have hDE : D ≤ E := (Real.exp_log hd).symm.le.trans (Real.exp_le_exp.mpr (by
    linarith only [hlog,hf,hB]))
  have hinv : 0 < d := inv_pos.mpr hd
  have hinv₁ : d ≤ 1 := inv_le_one_of_one_le₀ hD₁
  obtain ⟨hp,hps⟩ := profileSlope_bounds hs.le t
  change 0 ≤ p at hp
  change p ≤ scale at hps
  have hden := axialDenominator_pos hp hinv₁
  have hden₁ : 4+p*(1-d) ≤ 4+scale := by nlinarith only [hps,mul_nonneg hp hinv.le]
  refine ⟨div_le_div₀ (mul_nonneg (by norm_num) hinv.le)
    (mul_le_mul_of_nonneg_left (inv_anti₀ hd hDE) (by norm_num : (0:ℝ)≤4)) hden hden₁,
    axialWeight_le_one hp hinv₁,?_⟩
  exact div_le_div₀ (profileLapse_pos scale t).le (profileLapse_monotone hs.le hf)
    (Real.sqrt_pos.mpr hd) (Real.sqrt_le_sqrt hDE)

/-- The unweighted Hessian enters the weak Bochner source with a single
positive coefficient throughout the fixed-point family. Its losses depend
only on the capillary value and background tensor bounds and the fixed
height interval. There is no continuity modulus for the axial coefficient. -/
theorem uniform_first_trace_hessian_coercivity (scale floor ceiling capSq tensorBound : ℝ)
    (hs : 0 < scale) (hcap : 0 ≤ capSq) (hK : 0 ≤ tensorBound) :
    ∃ c > (0 : ℝ), ∃ N ≥ (0 : ℝ), ∀ (j : Input) (K : CovariantTensor) (a cap : ℝ),
      floor ≤ height 1 scale hs j → j.1 ≤ ceiling → |a| ≤ 1 →
      cap^2 ≤ capSq → tensorNormSq 1 K ≤ tensorBound →
      traceValue 1 (a • K) scale hs j = cap →
      (∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) →
      let H := j.2.2.2
      let χ := axialWeight (profileSlope scale (height 1 scale hs j)) (denominator 1 scale hs j)⁻¹
      let G := axialCriticalTrace χ H
      c ≤ χ ∧ χ ≤ 1 ∧ G^2 ≤ N ∧
        c*tensorNormSq 1 H-N/c ≤ tensorNormSq 1 H-(tensorTrace 1 H)^2 := by
  obtain ⟨c,hc,b₀,hb₀,hw⟩ := uniform_first_trace_weights scale floor ceiling hs
  let N := (2*capSq+6*tensorBound)/b₀^2
  refine ⟨c,hc,N,div_nonneg (by positivity) (sq_nonneg _),?_⟩
  intro j K a cap hf hB ha hcap' hK' heq haxis H χ G
  let b := fluxWeight 1 scale hs j
  let T := axialCriticalTrace χ K
  obtain ⟨hχ,hχ₁,hb⟩ := hw 1 j hf hB
  change c ≤ χ at hχ
  change χ ≤ 1 at hχ₁
  change b₀ ≤ b at hb
  have htr := orthonormal_axial_trace (a • K) scale hs j haxis
  rw [heq] at htr
  have hlin : cap = a*T+b*G := by
    rw [htr]
    simp only [T,G,H,axialCriticalTrace,transverseTrace,sumTensor,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,χ,b]
    ring
  have hT : T^2 ≤ 3*tensorBound := (axialCriticalTrace_square_le χ (hc.le.trans hχ) hχ₁ K).trans
    (mul_le_mul_of_nonneg_left hK' (by norm_num))
  have ha' : a^2 ≤ 1 := by simpa using (sq_le_sq₀ (abs_nonneg a) zero_le_one).2 ha
  have haT : (a*T)^2 ≤ 3*tensorBound := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right ha' (sq_nonneg T)).trans (by simpa only [one_mul] using hT)
  have hbg : (b*G)^2 ≤ 2*capSq+6*tensorBound := by
    rw [show b*G = cap-a*T by linarith only [hlin]]
    nlinarith only [sq_nonneg (cap+a*T),hcap',haT]
  have hG : G^2 ≤ N := by
    apply (le_div_iff₀ (sq_pos_of_pos hb₀)).mpr
    have hb2 := (sq_le_sq₀ hb₀.le (hb₀.le.trans hb)).mpr hb
    nlinarith only [mul_le_mul_of_nonneg_right hb2 (sq_nonneg G),hbg]
  have hnormal : (H 0 0)^2 ≤ tensorNormSq 1 H := by
    simp only [tensorNormSq_one,Fin.sum_univ_three]
    linarith only [sq_nonneg (H 0 1),sq_nonneg (H 0 2),sq_nonneg (H 1 0),
      sq_nonneg (H 1 1),sq_nonneg (H 1 2),sq_nonneg (H 2 0),sq_nonneg (H 2 1),sq_nonneg (H 2 2)]
  have hsplit : tensorTrace 1 H = (1-χ)*H 0 0+G := by
    simp only [tensorTrace_one,Fin.sum_univ_three,G,axialCriticalTrace,transverseTrace]
    ring
  have hcoerce := AxialCoercivity.trace_defect_lower_bound hc hχ hχ₁ hnormal hsplit
  exact ⟨hχ,hχ₁,hG,by linarith only [hcoerce,div_le_div_of_nonneg_right hG hc.le]⟩

open scoped Kronecker

private theorem metric_pairing_square_le (G H : CovariantTensor) (hg : G.PosDef) (df : CartesianPoint) :
    (tensorPairing H (G *ᵥ df) (G *ᵥ df))^2 ≤ tensorNormSq G H*(df ⬝ᵥ G *ᵥ df)^2 := by
  let X : SpatialIndex × SpatialIndex → ℝ := fun ij => H ij.1 ij.2
  let Y : SpatialIndex × SpatialIndex → ℝ := fun ij => df ij.1*df ij.2
  let S := G ⊗ₖ G
  have hY (ij : SpatialIndex × SpatialIndex) : (S *ᵥ Y) ij = (G *ᵥ df) ij.1*(G *ᵥ df) ij.2 := by
    simp only [S,Y,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    change (G ij.1 i*G ij.2 k)*(df i*df k) = _
    ring
  have hXY : X ⬝ᵥ S *ᵥ Y = tensorPairing H (G *ᵥ df) (G *ᵥ df) := by
    simp [dotProduct,hY,X,tensorPairing,Fintype.sum_prod_type,mul_assoc]
  have hYY : Y ⬝ᵥ S *ᵥ Y = (df ⬝ᵥ G *ᵥ df)^2 := by
    simp only [dotProduct,hY,Y,Fintype.sum_prod_type,pow_two,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hXX : X ⬝ᵥ S *ᵥ X = tensorNormSq G H := by
    simp [S,X,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,
      tensorNormSq,Finset.mul_sum,mul_comm,mul_left_comm]
  have h := (hg.kronecker hg).star_dotProduct_mulVec_mul_le X Y
  change star (star X ⬝ᵥ S *ᵥ Y)*(star X ⬝ᵥ S *ᵥ Y) ≤ (star X ⬝ᵥ S *ᵥ X)*(star Y ⬝ᵥ S *ᵥ Y) at h
  simpa only [star_trivial,hXX,hXY,hYY,pow_two] using h

private theorem axial_loss_eq (G : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) :
    let χ := axialWeight (profileSlope scale (height G scale hs j)) (denominator G scale hs j)⁻¹
    correction G scale hs j*slopeNormSq G j = 1-χ := by
  intro χ
  let D := denominator G scale hs j
  let q := slopeNormSq G j
  let t := height G scale hs j
  let l := profileLapse scale t
  let p := profileSlope scale t
  let d := D⁻¹
  have hq : 0 ≤ q := le_max_left _ _
  have hD : 0 < D := denominator_pos _ _ _ _
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hq)
  have hd₁ : d ≤ 1 := inv_le_one_of_one_le₀ hD₁
  have hresp := axialDenominator_pos (profileSlope_bounds hs.le t).1 hd₁
  change 0 < 4+p*(1-d) at hresp
  have hr : response G scale hs j = 4+p*(1-d) := by
    unfold response normSquareResponse
    rw [logarithmicSlope_profileLapse]
    rfl
  have hb : (fluxWeight G scale hs j)^2*q = 1-d := by
    change (l/Real.sqrt D)^2*q = 1-D⁻¹
    rw [div_pow,Real.sq_sqrt hD.le]
    field_simp [hD.ne']
    change l^2*q = 1+l^2*q-1
    ring
  change ((p+4)/response G scale hs j*(fluxWeight G scale hs j)^2)*q = 1-4*d/(4+p*(1-d))
  rw [mul_assoc,hb,hr]
  field_simp [hresp.ne']
  ring

private theorem trace_principal_entry_bound {G : CovariantTensor} (hg : G.PosDef)
    (scale : ℝ) (hs : 0 < scale) (j : Input) (M₀ : ℝ) (hM : 0 ≤ M₀)
    (hdiag : ∀ i, G i i ≤ M₀) (i k : SpatialIndex) :
    |tracePrincipal G scale hs j i k| ≤ M₀ := by
  let A := tracePrincipal G scale hs j
  let v := gradient G j
  have hA := tracePrincipal_posDef G hg scale hs j
  have hp := (profileSlope_bounds hs.le (height G scale hs j)).1
  have hr := response_pos G scale hs j
  have hcorr : 0 ≤ correction G scale hs j := mul_nonneg
    (div_nonneg (by linarith : 0 ≤ profileSlope scale (height G scale hs j)+4) hr.le) (sq_nonneg _)
  have hd (m : SpatialIndex) : A m m ≤ M₀ := by
    change G m m-correction G scale hs j*(v m*v m) ≤ M₀
    linarith only [mul_nonneg hcorr (mul_self_nonneg (v m)),hdiag m]
  let e : SpatialIndex → CartesianPoint := fun m => Pi.single m (1 : ℝ)
  have entry (m n : SpatialIndex) : e m ⬝ᵥ A *ᵥ e n = A m n := by
    simp [e,single_dotProduct,Matrix.col_apply]
  have hcs := hA.star_dotProduct_mulVec_mul_le (e i) (e k)
  change (star (star (e i) ⬝ᵥ A *ᵥ e k))*(star (e i) ⬝ᵥ A *ᵥ e k) ≤
    (star (e i) ⬝ᵥ A *ᵥ e i)*(star (e k) ⬝ᵥ A *ᵥ e k) at hcs
  simp only [star_trivial,entry] at hcs
  apply (sq_le_sq₀ (abs_nonneg _) hM).mp
  rw [sq_abs,pow_two,pow_two]
  exact hcs.trans (mul_le_mul (hd i) (hd k) (hA.diag_pos (i := k)).le hM)

private theorem trace_principal_tensor_bound {G : CovariantTensor} (hg : G.PosDef)
    (scale : ℝ) (hs : 0 < scale) (j : Input) (K : CovariantTensor) (M₀ K₀ : ℝ)
    (hM : 0 ≤ M₀) (hdiag : ∀ i, G i i ≤ M₀) (hK : ∀ i k, |K i k| ≤ K₀) :
    |∑ i, ∑ k, tracePrincipal G scale hs j i k*K i k| ≤ 9*M₀*K₀ := by
  have hentry (i k : SpatialIndex) : |tracePrincipal G scale hs j i k*K i k| ≤ M₀*K₀ := by
    rw [abs_mul]
    exact mul_le_mul (trace_principal_entry_bound hg scale hs j M₀ hM hdiag i k) (hK i k) (abs_nonneg _) hM
  have hsum {T : SpatialIndex → ℝ} {b : ℝ} (h : ∀ i, |T i| ≤ b) : |∑ i, T i| ≤ 3*b := by
    rw [Fin.sum_univ_three]
    exact (abs_add_le _ _).trans (by linarith only [abs_add_le (T 0) (T 1),h 0,h 1,h 2])
  exact (hsum (fun i => hsum (hentry i))).trans_eq (by ring)

private theorem metric_trace_defect_lower (G H : CovariantTensor) (hg : G.PosDef) (df : CartesianPoint)
    (corr χ c : ℝ) (hc : 0 < c) (hχ : c ≤ χ) (h₁ : χ ≤ 1)
    (hrel : corr*(df ⬝ᵥ G *ᵥ df) = 1-χ) :
    let projected := tensorTrace G H-corr*tensorPairing H (G *ᵥ df) (G *ᵥ df)
    c*tensorNormSq G H-projected^2/c ≤ tensorNormSq G H-(tensorTrace G H)^2 := by
  intro projected
  let q := df ⬝ᵥ G *ᵥ df
  let V := G *ᵥ df
  let U := tensorPairing H V V
  have hcs : U^2 ≤ tensorNormSq G H*q^2 := metric_pairing_square_le G H hg df
  by_cases hq : q=0
  · have hz : U=0 := by rw [hq] at hcs; nlinarith only [hcs,sq_nonneg U]
    have hnon : 0 ≤ tensorNormSq G H := by
      have hn := (hg.posSemidef.kronecker hg.posSemidef).dotProduct_mulVec_nonneg
        (fun ij : SpatialIndex × SpatialIndex => H ij.1 ij.2)
      simpa [tensorNormSq,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,
        Finset.mul_sum,mul_comm,mul_left_comm] using hn
    apply AxialCoercivity.trace_defect_lower_bound (directional := 0) hc hχ h₁
    · simpa only [zero_pow (by decide : (2:ℕ)≠0)] using hnon
    · change tensorTrace G H = (1-χ)*0+(tensorTrace G H-corr*U)
      rw [hz]; ring
  · apply AxialCoercivity.trace_defect_lower_bound (directional := U/q) hc hχ h₁
    · rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero hq)]
      exact hcs
    · change tensorTrace G H = (1-χ)*(U/q)+(tensorTrace G H-corr*U)
      rw [← hrel]
      change _ = corr*q*(U/q)+_
      field_simp [hq]
      ring

private theorem metric_ricci_loss {G : CovariantTensor} (hg : G.PosDef)
    (df : CartesianPoint) (Ric : CovariantTensor) (M₀ R₀ qBound : ℝ)
    (hM : 0 ≤ M₀) (hdiag : ∀ i, G i i ≤ M₀)
    (hRic : ∀ i k, |Ric i k| ≤ R₀) (hq : df ⬝ᵥ G *ᵥ df ≤ qBound) :
    -(9*M₀*qBound*R₀) ≤ ∑ i, ∑ k, (G *ᵥ df) i*(G *ᵥ df) k*Ric i k := by
  let v := G *ᵥ df
  have hq₀ : 0 ≤ df ⬝ᵥ G *ᵥ df := by simpa only [star_trivial] using hg.posSemidef.dotProduct_mulVec_nonneg df
  have hV (i : SpatialIndex) : (v i)^2 ≤ M₀*qBound := by
    let e : CartesianPoint := Pi.single i 1
    have hcs := hg.star_dotProduct_mulVec_mul_le e df
    simp [e,star_trivial,Matrix.col_apply] at hcs
    exact (show (v i)^2 ≤ G i i*(df ⬝ᵥ G *ᵥ df) by simpa only [v,pow_two] using hcs).trans
      (mul_le_mul (hdiag i) hq hq₀ hM)
  have hentry (i k : SpatialIndex) : -(M₀*qBound*R₀) ≤ v i*v k*Ric i k := by
    have hprod : |v i*v k| ≤ M₀*qBound := abs_le.mpr
      ⟨by nlinarith only [hV i,hV k,sq_nonneg (v i+v k)],by nlinarith only [hV i,hV k,sq_nonneg (v i-v k)]⟩
    have hbound : |v i*v k*Ric i k| ≤ M₀*qBound*R₀ := by
      rw [abs_mul]; exact mul_le_mul hprod (hRic i k) (abs_nonneg _) (mul_nonneg hM (hq₀.trans hq))
    exact (abs_le.mp hbound).1
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun k _ => hentry i k
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  linarith only [hsum]

private theorem uniform_metric_bochner_lower (scale floor ceiling capBound matrixBound tensorBound ricBound : ℝ)
    (hs : 0 < scale) (hcap : 0 ≤ capBound) (hM : 0 ≤ matrixBound) (hK : 0 ≤ tensorBound) (hR : 0 ≤ ricBound) :
    ∃ c > (0 : ℝ), ∃ N ≥ (0 : ℝ), ∀ (G K Ric : CovariantTensor) (j : Input) (a cap : ℝ),
      G.PosDef → (∀ i, G i i ≤ matrixBound) → (∀ i k, |K i k| ≤ tensorBound) →
      (∀ i k, |Ric i k| ≤ ricBound) →
      floor ≤ height G scale hs j → j.1 ≤ ceiling → |a| ≤ 1 → |cap| ≤ capBound →
      traceValue G (a • K) scale hs j = cap →
      let H := j.2.2.2
      let v := gradient G j
      c*tensorNormSq G H-N ≤ tensorNormSq G H-(tensorTrace G H)^2 +
        ∑ i, ∑ k, v i*v k*Ric i k := by
  obtain ⟨c,hc,b₀,hb₀,hw⟩ := uniform_first_trace_weights scale floor ceiling hs
  let forceBound := (capBound+9*matrixBound*tensorBound)/b₀
  let qBound := 1/b₀^2
  let N := forceBound^2/c + 9*matrixBound*qBound*ricBound
  have hC : 0 ≤ forceBound := by dsimp [forceBound]; positivity
  have hqB : 0 ≤ qBound := by dsimp [qBound]; positivity
  refine ⟨c,hc,N,?_,?_⟩
  · dsimp [N]; positivity
  intro G K Ric j a cap hG hd hK' hR' hf hz ha hcap' htrace H v
  let b := fluxWeight G scale hs j
  let q := slopeNormSq G j
  let χ := axialWeight (profileSlope scale (height G scale hs j)) (denominator G scale hs j)⁻¹
  let corr := correction G scale hs j
  let T := tensorTrace G H-corr*tensorPairing H v v
  let Ktr := ∑ i, ∑ k, tracePrincipal G scale hs j i k*K i k
  have hvq : j.2.2.1 ⬝ᵥ G *ᵥ j.2.2.1 = q := by
    apply (max_eq_right _).symm
    simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg j.2.2.1
  have hq : 0 ≤ q := le_max_left _ _
  obtain ⟨hχ,hχ₁,hb⟩ := hw G j hf hz
  change c ≤ χ at hχ
  change χ ≤ 1 at hχ₁
  change b₀ ≤ b at hb
  have hKtr : |Ktr| ≤ 9*matrixBound*tensorBound :=
    trace_principal_tensor_bound hG scale hs j K matrixBound tensorBound hM hd hK'
  have heq : cap = a*Ktr+b*T := by
    rw [← htrace]
    unfold traceValue
    simp only [sumTensor,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Ktr,T,H,v,corr,b,
      tracePrincipal,Matrix.sub_apply,vecMulVec_apply,tensorPairing,tensorTrace,
      Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hab : |b*T| ≤ capBound+9*matrixBound*tensorBound := by
    rw [show b*T=cap-a*Ktr by linarith only [heq]]
    exact (abs_sub _ _).trans (add_le_add hcap' (by
      rw [abs_mul]; simpa only [one_mul] using mul_le_mul ha hKtr (abs_nonneg _) zero_le_one))
  have hTb : |T| ≤ forceBound := by
    apply (le_div_iff₀ hb₀).mpr
    rw [abs_mul,abs_of_nonneg (hb₀.le.trans hb)] at hab
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg T)).trans (by linarith only [hab,mul_comm |T| b])
  have hT2 : T^2 ≤ forceBound^2 := (sq_le_sq.mpr (hTb.trans (le_abs_self forceBound)))
  have hrel : corr*(j.2.2.1 ⬝ᵥ G *ᵥ j.2.2.1) = 1-χ := hvq ▸ axial_loss_eq G scale hs j
  have hcoerce := metric_trace_defect_lower G H hG j.2.2.1 corr χ c hc hχ hχ₁ hrel
  change c*tensorNormSq G H-T^2/c ≤ tensorNormSq G H-(tensorTrace G H)^2 at hcoerce
  have hqBound : q ≤ qBound := by
    let l := profileLapse scale (height G scale hs j)
    let D := denominator G scale hs j
    have hD := denominator_pos G scale hs j
    have hterm : b^2*q ≤ 1 := by
      change (l/Real.sqrt D)^2*q ≤ 1
      rw [div_pow,Real.sq_sqrt hD.le,div_mul_eq_mul_div,div_le_one hD]
      change l^2*q ≤ 1+l^2*q
      linarith
    apply (le_div_iff₀ (sq_pos_of_pos hb₀)).mpr
    nlinarith only [hterm,mul_le_mul_of_nonneg_right ((sq_le_sq₀ hb₀.le (hb₀.le.trans hb)).mpr hb) hq]
  have hric := metric_ricci_loss hG j.2.2.1 Ric matrixBound ricBound qBound hM hd hR' (hvq.le.trans hqBound)
  change -(9*matrixBound*qBound*ricBound) ≤ ∑ i, ∑ k, v i*v k*Ric i k at hric
  unfold N
  linarith only [hcoerce,hric,div_le_div_of_nonneg_right hT2 hc.le]

/-- On a whole unnormalized coordinate patch the C² classical trace
equation makes the Bochner source dominate the unweighted covariant Hessian
square. All constants precede the fields. The geometric inputs are bounds
on the diagonal of the inverse metric and the entries of K and Ricci. -/
theorem uniform_chart_first_bochner_lower (scale floor ceiling capBound matrixBound tensorBound ricBound : ℝ)
    (hs : 0 < scale) (hcap : 0 ≤ capBound) (hM : 0 ≤ matrixBound)
    (hK : 0 ≤ tensorBound) (hR : 0 ≤ ricBound) :
    ∃ κ > (0 : ℝ), ∃ N ≥ (0 : ℝ), ∀ (D : Set M) (data : SmoothInitialData M)
      (F Z : M → ℝ) (a τ : ℝ), |a| ≤ 1 → SolvesFirstTrace D data F Z a scale τ hs →
      ∀ (c : SmoothCoordinateChart M) (x : SpatialPoint), x ∈ c.chart.target →
      c.chart.symm x ∈ interior D ∩ (𝓡∂ 3).interior M →
      let g := c.metricInCoordinates data
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let H := jetHessian g x (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x)
      (∀ i, (g x)⁻¹ i i ≤ matrixBound) → (∀ i k, |c.tensorInCoordinates data x i k| ≤ tensorBound) →
      (∀ i k, |coordinateRicci g x i k| ≤ ricBound) →
      floor ≤ c.profileHeightInChart data scale hs z f x → z x ≤ ceiling → |τ*f x| ≤ capBound →
      c.volumeDensity data x*(κ*tensorNormSq (g x)⁻¹ H-N) ≤ c.bochnerDivergenceDensity data f x := by
  obtain ⟨κ,hκ,N,hN,hbound⟩ := uniform_metric_bochner_lower scale floor ceiling capBound matrixBound tensorBound
    ricBound hs hcap hM hK hR
  refine ⟨κ,hκ,N,hN,?_⟩
  intro D data F Z a τ ha hfirst c x hx hreg g f z H hg hK' hRic hf hz hcap'
  let j := joinChartJet g f z x
  have hq := chart_slope_eq_coordinate_jet c data f z x hx
  have ht : c.profileHeightInChart data scale hs z f x = height (g x)⁻¹ scale hs j := by
    unfold profileHeightInChart height; rw [hq]; rfl
  obtain ⟨hregf,heq⟩ := hfirst c x hx hreg
  rw [chart_first_jet_eq_local_jet c data F Z x hregf] at heq
  have h := hbound (g x)⁻¹ (c.tensorInCoordinates data x) (fun i k => coordinateRicci g x i k)
    j a (τ*f x) (c.metricInCoordinates_posDef data hx).inv hg hK' hRic (hf.trans_eq ht) hz ha hcap' heq
  exact mul_le_mul_of_nonneg_left h (c.volumeDensity_pos data hx).le

/-- The principal of the weak squared-gradient equation is elliptic relative
to the metric and the vector G grad f in its flux is uniformly bounded on
each fixed chart. The scalar coefficients require only the height interval. -/
theorem uniform_slope_equation_coefficients (scale floor ceiling capBound matrixBound tensorBound : ℝ)
    (hs : 0 < scale) (_hcap : 0 ≤ capBound) (hM : 0 ≤ matrixBound) (_hK : 0 ≤ tensorBound) :
    ∃ κ > (0 : ℝ), ∃ Q > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (c : SmoothCoordinateChart M)
      (data : SmoothInitialData M) (f Z : SpatialPoint → ℝ) (K : TensorField)
      (a τ : ℝ) (y : SpatialPoint), y ∈ c.chart.target → |a| ≤ 1 →
      let g := (c.metricInCoordinates data y)⁻¹
      let t := c.profileHeightInChart data scale hs Z f y
      let v := jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y)
      let A : CovariantTensor := fun i k => chartHeightAxial c data scale hs Z f y i k
      let forcing := chartNormalizedFirstForcing c data scale τ a hs f Z K y
      (∀ i, g i i ≤ matrixBound) → (∀ i k, |K y i k| ≤ tensorBound) →
      floor ≤ t → Z y ≤ ceiling → |τ*f y| ≤ capBound →
      c.profileSlopeSquareInChart data f y ≤ Q ∧ (∀ i, |forcing*v i| ≤ C) ∧
      ∀ ξ : CartesianPoint, κ*(ξ ⬝ᵥ g *ᵥ ξ) ≤ ξ ⬝ᵥ A *ᵥ ξ ∧ ξ ⬝ᵥ A *ᵥ ξ ≤ ξ ⬝ᵥ g *ᵥ ξ := by
  obtain ⟨κ,hκ,b₀,hb₀,hw⟩ := uniform_first_trace_weights scale floor ceiling hs
  let Q := 1/b₀^2
  let V := Real.sqrt (matrixBound*Q)
  let L := (capBound+9*matrixBound*tensorBound)/b₀
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨κ,hκ,Q,hQ,L*V,mul_nonneg hL (Real.sqrt_nonneg _),?_⟩
  intro c data f Z K a τ y hy ha g t v A forcing hd hK' hf hZ hcap'
  let j := joinChartJet (c.metricInCoordinates data) f Z y
  let q := slopeNormSq g j
  let b := fluxWeight g scale hs j
  let corr := correction g scale hs j
  let χ := axialWeight (profileSlope scale (height g scale hs j)) (denominator g scale hs j)⁻¹
  have hg : g.PosDef := (c.metricInCoordinates_posDef data hy).inv
  have hangle : j.2.2.1 ⬝ᵥ g *ᵥ j.2.2.1 = q := by
    apply (max_eq_right _).symm
    simpa only [star_trivial] using hg.posSemidef.dotProduct_mulVec_nonneg j.2.2.1
  have hq : 0 ≤ q := le_max_left _ _
  have hcoord : c.profileSlopeSquareInChart data f y=q := chart_slope_eq_coordinate_jet c data f Z y hy
  have ht : t=height g scale hs j := by unfold t profileHeightInChart height; rw [hcoord]; rfl
  have hA : A = tracePrincipal g scale hs j := chart_axial_eq_trace_principal c data scale hs f Z y hy
  obtain ⟨hχ,hχ₁,hb⟩ := hw g j (hf.trans_eq ht) hZ
  change κ ≤ χ at hχ
  change b₀ ≤ b at hb
  have hrel : corr*q=1-χ := axial_loss_eq g scale hs j
  have hcorr : 0 ≤ corr := mul_nonneg
    (div_nonneg (by linarith only [(profileSlope_bounds hs.le (height g scale hs j)).1] :
      0 ≤ profileSlope scale (height g scale hs j)+4) (response_pos _ _ _ _).le) (sq_nonneg _)
  have hqBound : q ≤ Q := by
    let l := profileLapse scale (height g scale hs j)
    let D := denominator g scale hs j
    have hD := denominator_pos g scale hs j
    have hterm : b^2*q ≤ 1 := by
      change (l/Real.sqrt D)^2*q ≤ 1
      rw [div_pow,Real.sq_sqrt hD.le,div_mul_eq_mul_div,div_le_one hD]
      change l^2*q ≤ 1+l^2*q
      linarith
    apply (le_div_iff₀ (sq_pos_of_pos hb₀)).mpr
    nlinarith only [hterm,mul_le_mul_of_nonneg_right ((sq_le_sq₀ hb₀.le (hb₀.le.trans hb)).mpr hb) hq]
  have hKtr : |chartTensorTrace c data scale hs Z f K y| ≤ 9*matrixBound*tensorBound := by
    change |∑ i, ∑ k, A i k*K y i k| ≤ _
    rw [hA]
    exact trace_principal_tensor_bound hg scale hs j (K y) matrixBound tensorBound hM hd hK'
  have hforce : |forcing| ≤ L := by
    change |(τ*f y-a*chartTensorTrace c data scale hs Z f K y)/
      (profileLapse scale t/Real.sqrt (1+(profileLapse scale t)^2*c.profileSlopeSquareInChart data f y))| ≤ L
    rw [ht,hcoord]
    change |(τ*f y-a*chartTensorTrace c data scale hs Z f K y)/b| ≤ L
    rw [abs_div,abs_of_nonneg (hb₀.le.trans hb)]
    apply div_le_div₀ (by positivity) _ hb₀ hb
    exact (abs_sub _ _).trans (add_le_add hcap' (by
      rw [abs_mul]; simpa only [one_mul] using mul_le_mul ha hKtr (abs_nonneg _) zero_le_one))
  have hv : v = g *ᵥ j.2.2.1 := rfl
  refine ⟨hcoord.le.trans hqBound,?_,?_⟩
  · intro i
    let e : CartesianPoint := Pi.single i 1
    have hcs := hg.star_dotProduct_mulVec_mul_le e j.2.2.1
    simp [e,Matrix.col_apply] at hcs
    have hV : (v i)^2 ≤ matrixBound*Q :=
      (show (v i)^2 ≤ g i i*q by simpa only [hv,pow_two,← hangle] using hcs).trans
      (mul_le_mul (hd i) hqBound hq hM)
    have habs : |v i| ≤ V := by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs,Real.sq_sqrt (mul_nonneg hM hQ.le)]; exact hV
    rw [abs_mul]
    exact mul_le_mul hforce habs (abs_nonneg _) hL
  · intro ξ
    have hn : 0 ≤ ξ ⬝ᵥ g *ᵥ ξ := by simpa only [star_trivial] using hg.posSemidef.dotProduct_mulVec_nonneg ξ
    have hcs : (ξ ⬝ᵥ v)^2 ≤ (ξ ⬝ᵥ g *ᵥ ξ)*q := by
      simpa only [hv,← hangle,pow_two,star_trivial] using hg.star_dotProduct_mulVec_mul_le ξ j.2.2.1
    have hpair : ξ ⬝ᵥ A *ᵥ ξ = ξ ⬝ᵥ g *ᵥ ξ-corr*(ξ ⬝ᵥ v)^2 := by
      rw [hA]
      change ξ ⬝ᵥ (g-corr • vecMulVec v v) *ᵥ ξ = _
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
        vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul,dotProduct_comm v ξ,pow_two]
    rw [hpair]
    constructor
    · have hl := mul_le_mul_of_nonneg_right hχ hn
      nlinarith only [hl,mul_le_mul_of_nonneg_left hcs hcorr,
        congrArg (fun r => r*(ξ ⬝ᵥ g *ᵥ ξ)) hrel]
    · linarith only [mul_nonneg hcorr (sq_nonneg (ξ ⬝ᵥ v))]

/-- Tested coercive differential inequality for the first-profile gradient
energy on an arbitrary interior coordinate patch. It permits nonzero K,
curvature in all directions and nonstationary profiles. Only fixed geometric
coefficient bounds and scalar value bounds enter the constants. -/
theorem uniform_weak_first_gradient_estimate [T2Space M]
    (scale floor ceiling capBound matrixBound tensorBound ricBound : ℝ)
    (hs : 0 < scale) (hcap : 0 ≤ capBound) (hM : 0 ≤ matrixBound)
    (hK : 0 ≤ tensorBound) (hR : 0 ≤ ricBound) :
    ∃ κ > (0 : ℝ), ∃ N ≥ (0 : ℝ), ∀ (D : Set M) (data : SmoothInitialData M)
      (F Z : M → ℝ) (a τ : ℝ), |a| ≤ 1 → SolvesFirstTrace D data F Z a scale τ hs →
      ∀ (c : SmoothCoordinateChart M), (∀ y ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint y) →
      ∀ U : Set SpatialPoint, IsOpen U → U ⊆ c.chart.target →
      (∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M) →
      let g := c.metricInCoordinates data
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let t := c.profileHeightInChart data scale hs z f
      let H := fun y => jetHessian g y (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y)
      let q := c.profileSlopeSquareInChart data f
      let v := fun y => jetGradient g y (fderiv ℝ f y)
      let A := chartHeightAxial c data scale hs z f
      let G := chartNormalizedFirstForcing c data scale τ a hs f z (c.tensorInCoordinates data)
      (∀ y ∈ U, ∀ i, (g y)⁻¹ i i ≤ matrixBound) →
      (∀ y ∈ U, ∀ i k, |c.tensorInCoordinates data y i k| ≤ tensorBound) →
      (∀ y ∈ U, ∀ i k, |coordinateRicci g y i k| ≤ ricBound) →
      (∀ y ∈ U, floor ≤ t y) → (∀ y ∈ U, z y ≤ ceiling) → (∀ y ∈ U, |τ*f y| ≤ capBound) →
      ∀ test : SpatialPoint → ℝ, ContDiffOn ℝ 1 test U → HasCompactSupport test → tsupport test ⊆ U →
      (∀ y ∈ U, 0 ≤ test y) →
      (∫ y in U, c.volumeDensity data y*(κ*tensorNormSq (g y)⁻¹ (H y)-N)*test y) ≤
        -(∑ k, ∫ y in U, c.volumeDensity data y *
          ((∑ i, A y i k*(partialDerivative i q y/2))-G y*v y k)*partialDerivative k test y) := by
  obtain ⟨κ,hκ,N,hN,hbound⟩ := uniform_chart_first_bochner_lower (M := M) scale floor ceiling capBound
    matrixBound tensorBound ricBound hs hcap hM hK hR
  refine ⟨κ,hκ,N,hN,?_⟩
  intro D data F Z a τ ha hfirst c hint U ho hu hr g f z t H q v A G hg hK' hRic hf hz hcap' test ht hc hts ht₀
  have hC : ContDiffOn ℝ 2 f U := fun y hy => (hfirst c y (hu hy) (hr y hy)).1.contDiffWithinAt
  have heq := slope_square_weak_equation_of_first_trace c data hint scale τ a hs ho hu f z
    (c.tensorInCoordinates data) hC (fun y hy => chart_trace_equation_of_classical_solution D data F Z
      a scale τ hs hfirst c y (hu hy) (hr y hy)) test ht hc hts
  change (∑ k, ∫ y in U, c.volumeDensity data y *
      ((∑ i, A y i k*(partialDerivative i q y/2))-G y*v y k)*partialDerivative k test y) =
    ∫ y in U, -(c.bochnerDivergenceDensity data f y)*test y at heq
  rw [heq]
  simp_rw [neg_mul]
  rw [integral_neg,neg_neg]
  let lo := fun y => c.volumeDensity data y*(κ*tensorNormSq (g y)⁻¹ (H y)-N)
  let hi := c.bochnerDivergenceDensity data f
  have hhi : ContinuousOn hi U := c.bochnerDivergenceDensity_continuousOn data ho hu hC
  have hilo (y : SpatialPoint) (hy : y ∈ U) : lo y ≤ hi y :=
    hbound D data F Z a τ ha hfirst c y (hu hy) (hr y hy) (hg y hy) (hK' y hy) (hRic y hy)
      (hf y hy) (hz y hy) (hcap' y hy)
  have hjet := chart_jet_continuousOn c data ho hu f (fun _ => 0) hC contDiffOn_const
  have hH : ContinuousOn H U := continuous_snd.comp_continuousOn
    (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hjet))
  have hinverse (i k : SpatialIndex) : ContinuousOn (fun y => (g y)⁻¹ i k) U := by
    intro y hy
    have h := contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (hu hy))
      (c.metricInCoordinates_posDef data (hu hy)).det_pos.ne'
    exact ((tensorEntryMap i k).continuous.continuousAt.comp h.continuousAt).continuousWithinAt
  have hHentry (i k : SpatialIndex) : ContinuousOn (fun y => H y i k) U :=
    (tensorEntryMap i k).continuous.comp_continuousOn hH
  have hnorm : ContinuousOn (fun y => tensorNormSq (g y)⁻¹ (H y)) U := by
    apply continuousOn_finsetSum; intro i _
    apply continuousOn_finsetSum; intro k _
    apply continuousOn_finsetSum; intro m _
    apply continuousOn_finsetSum; intro n _
    exact (((hinverse i m).mul (hinverse k n)).mul (hHentry i k)).mul (hHentry m n)
  have hvol : ContinuousOn (c.volumeDensity data) U := fun y hy =>
    (c.volumeDensity_contDiffAt data (hu hy)).continuousAt.continuousWithinAt
  have hlo : ContinuousOn lo U := hvol.mul ((continuousOn_const.mul hnorm).sub continuousOn_const)
  have htest (T : SpatialPoint → ℝ) :
      (∫ y in U, T y*test y) = ∫ y in tsupport test, T y*test y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet hts
    intro y hy
    simp [image_eq_zero_of_notMem_tsupport (fun h => hy.2 h)]
  change (∫ y in U, lo y*test y) ≤ ∫ y in U, hi y*test y
  rw [htest lo,htest hi]
  apply integral_mono_ae (((hlo.mul ht.continuousOn).mono hts).integrableOn_compact hc)
    (((hhi.mul ht.continuousOn).mono hts).integrableOn_compact hc)
  filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
  exact mul_le_mul_of_nonneg_right (hilo y (hts hy)) (ht₀ y (hts hy))

end JSPPenrose.FixedProfileJet
