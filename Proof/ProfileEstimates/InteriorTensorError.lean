module

public import ProfileEstimates.TensorPerturbation
public import ProfileEstimates.FiniteJetScalarCutoff

@[expose] public section

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Matrix CoupledWarp ClosedFloorEstimates

def axisEntry (ω : ℝ) (i : SpatialIndex) : ℝ := if i = 0 then ω else 0

/-- In a normal frame at a critical height, the derivative of the slope
in direction i is Hᵢⱼ − (Hw)ᵢ wⱼ. -/
def criticalSlopeDerivative (ω : ℝ) (H : CovariantTensor) (i j : SpatialIndex) : ℝ :=
  H i j - H i 0 * ω * axisEntry ω j

/-- Rational projected inverse metric evaluated on a varying slope vector. -/
def slopeProjection (p : ℝ) (v : CartesianPoint) (i j : SpatialIndex) : ℝ :=
  (if i = j then 1 else 0) - (p+4)*v i*v j/(4+p*∑ k, (v k)^2)

/-- Entries of the slope-weighted derivative of the projected inverse metric. -/
def scaledProjectionDerivative (χ : ℝ) (H : CovariantTensor) (i j k : SpatialIndex) : ℝ :=
  if j = 0 then
    if k = 0 then -2*χ*(1-χ)*H i 0 else -(1-χ)*H i k
  else if k = 0 then -(1-χ)*H i j else 0

theorem slope_projection_derivative_on_axis (p ω : ℝ) (hp : 0 ≤ p)
    (H : CovariantTensor) (i j k : SpatialIndex) :
    let v := fun (s : ℝ) (m : SpatialIndex) => axisEntry ω m + s*criticalSlopeDerivative ω H i m
    let χ := 4*(1-ω^2)/(4+p*ω^2)
    HasDerivAt (fun s => ω*slopeProjection p (v s) j k)
      (scaledProjectionDerivative χ H i j k) 0 := by
  intro v χ
  have hv (m : SpatialIndex) : HasDerivAt (fun s => v s m) (criticalSlopeDerivative ω H i m) 0 := by
    simpa [v] using ((hasDerivAt_id (0 : ℝ)).mul_const (criticalSlopeDerivative ω H i m)).const_add (axisEntry ω m)
  have hden : 4+p*ω^2 ≠ 0 := by positivity
  have hsum : HasDerivAt (fun s => ∑ m, (v s m)^2)
      (∑ m, 2*(v 0 m)*criticalSlopeDerivative ω H i m) 0 := by
    apply HasDerivAt.fun_sum
    intro m _
    simpa only [show (2:ℕ)-1 = 1 from rfl, pow_one, Nat.cast_ofNat] using (hv m).fun_pow 2
  have hd : 4+p*∑ m, (v 0 m)^2 ≠ 0 := by simpa [v,axisEntry,Fin.sum_univ_three] using hden
  have hn := (((hv j).const_mul (p+4)).mul (hv k)).div ((hsum.const_mul p).const_add 4) hd
  have h := ((hasDerivAt_const (0 : ℝ) (if j=k then (1:ℝ) else 0)).sub hn).const_mul ω
  apply h.congr_deriv
  fin_cases j <;> fin_cases k <;>
    simp [v,χ,scaledProjectionDerivative,criticalSlopeDerivative,axisEntry] <;>
    field_simp [hden] <;> ring

/-- At a normalized contact this is the trace correction and drift contraction
after the product rule. D i j k denotes the covariant derivative ∇ᵢKⱼₖ. -/
def normalTensorError (a γ ω χ : ℝ) (K H : CovariantTensor)
    (D : SpatialIndex → CovariantTensor) : ℝ :=
  let A := fun (i k : SpatialIndex) => if i = k then (if i = 0 then χ else 1) else 0
  let L := scaledProjectionDerivative χ H
  (-a)*(∑ j, ∑ k, (L 0 j k*K j k + ω*A j k*D 0 j k)) +
    γ*(∑ i, ∑ k, (L k i k*K 0 i + ω*A i k*D k 0 i +
       ∑ m, A i k*K m i*H k m))

def weightedNormalHessian (χ : ℝ) (H : CovariantTensor) (i k : SpatialIndex) : ℝ :=
  if i = 0 ∧ k = 0 then χ*H i k else H i k

def tensorErrorCoefficient (a γ χ : ℝ) (K : CovariantTensor) (i k : SpatialIndex) : ℝ :=
  if i = 0 ∧ k = 0 then (γ+2*(a-γ)*(1-χ))*K 0 0
  else if i = 0 ∨ k = 0 then (γ*χ+a*(1-χ))*K i k
  else γ*K i k - (if i=k then γ*(1-χ)*K 0 0 else 0)

def directionalTensorError (a γ χ : ℝ) (D : SpatialIndex → CovariantTensor) : ℝ :=
  (γ-a)*χ*D 0 0 0 - a*(D 0 1 1+D 0 2 2) + γ*(D 1 0 1+D 2 0 2)

/-- The normal Hessian appears only as χ H₀₀. This identity includes both
derivatives of the projected metric and all derivatives of the tensor. -/
theorem normal_tensor_error_eq (a γ ω χ : ℝ) (K H : CovariantTensor)
    (D : SpatialIndex → CovariantTensor) (hK : ∀ i j, K i j = K j i)
    (hH : ∀ i j, H i j = H j i) :
    normalTensorError a γ ω χ K H D =
      (∑ i, ∑ k, tensorErrorCoefficient a γ χ K i k * weightedNormalHessian χ H i k) +
        ω*directionalTensorError a γ χ D := by
  simp [normalTensorError,scaledProjectionDerivative,weightedNormalHessian,tensorErrorCoefficient,
    directionalTensorError,Fin.sum_univ_three,hK 1 0,hK 2 0,hK 2 1,hH 1 0,hH 2 0,hH 2 1]
  ring

theorem weighted_hessian_square_le_twice_energy (χ : ℝ) (hχ : 0 ≤ χ) (hχ₁ : χ ≤ 1)
    (H : CovariantTensor) :
    (∑ i, ∑ k, (weightedNormalHessian χ H i k)^2) ≤ 2*axialCriticalEnergy χ H := by
  let t := H 1 1 + H 2 2
  have hr : 0 ≤ χ*(1-χ)*(H 0 0)^2 + χ*(H 0 0+t)^2 + (1-χ)*t^2 := by
    have : 0 ≤ 1-χ := sub_nonneg.mpr hχ₁
    positivity
  simp [weightedNormalHessian,axialCriticalEnergy,axialCriticalTrace,transverseTrace,tensorTrace_one,
    tensorNormSq_one,Fin.sum_univ_three]
  dsimp only [t] at hr
  nlinarith only [hr]

private theorem abs_convex_le (w u v b : ℝ) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    (hu : |u| ≤ b) (hv : |v| ≤ b) : |w*u+(1-w)*v| ≤ b := by
  calc
    _ ≤ |w*u|+|(1-w)*v| := abs_add_le _ _
    _ = w*|u|+(1-w)*|v| := by rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg (sub_nonneg.mpr hw₁)]
    _ ≤ w*b+(1-w)*b := add_le_add (mul_le_mul_of_nonneg_left hu hw)
      (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hw₁))
    _ = b := by ring

private theorem mul_sq_le (c x b : ℝ) (hc : |c| ≤ b) : (c*x)^2 ≤ b^2*x^2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hc.trans (le_abs_self b))) (sq_nonneg x)

/-- The coefficients of the differentiated tensor terms stay bounded as
the axial eigenvalue tends to zero. -/
theorem tensor_error_coefficient_square_bound (a γ χ : ℝ) (ha : |a| ≤ 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hχ : 0 ≤ χ) (hχ₁ : χ ≤ 1) (K : CovariantTensor) :
    (∑ i, ∑ k, (tensorErrorCoefficient a γ χ K i k)^2) ≤ 13*tensorNormSq 1 K := by
  have hg : |γ| ≤ 1 := (abs_of_nonneg hγ).le.trans hγ₁
  have hax : |γ+2*(a-γ)*(1-χ)| ≤ 3 := by
    rw [show γ+2*(a-γ)*(1-χ) = χ*γ+(1-χ)*(2*a-γ) by ring]
    obtain ⟨hlo,hhi⟩ := abs_le.mp ha
    exact abs_convex_le χ _ _ 3 hχ hχ₁ (by linarith only [hg]) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hmix := abs_convex_le χ γ a 1 hχ hχ₁ hg ha
  have hc : |γ*(1-χ)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hγ,abs_of_nonneg (sub_nonneg.mpr hχ₁)]
    calc γ*(1-χ) ≤ 1*(1-χ) := mul_le_mul_of_nonneg_right hγ₁ (sub_nonneg.mpr hχ₁)
         _ ≤ 1 := by linarith only [hχ]
  have hdiag (x : ℝ) : (γ*x-γ*(1-χ)*K 0 0)^2 ≤ 2*x^2+2*(K 0 0)^2 := by
    nlinarith only [mul_sq_le γ x 1 hg,mul_sq_le _ (K 0 0) 1 hc,
      sq_nonneg (γ*x+γ*(1-χ)*K 0 0)]
  simp [tensorErrorCoefficient,tensorNormSq_one,Fin.sum_univ_three]
  nlinarith only [mul_sq_le _ (K 0 0) 3 hax,mul_sq_le _ (K 0 1) 1 hmix,
    mul_sq_le _ (K 0 2) 1 hmix,mul_sq_le _ (K 1 0) 1 hmix,mul_sq_le _ (K 2 0) 1 hmix,
    hdiag (K 1 1),hdiag (K 2 2),mul_sq_le γ (K 1 2) 1 hg,mul_sq_le γ (K 2 1) 1 hg,
    sq_nonneg (K 0 1),sq_nonneg (K 0 2),sq_nonneg (K 1 0),sq_nonneg (K 2 0),
    sq_nonneg (K 1 1),sq_nonneg (K 1 2),sq_nonneg (K 2 1),sq_nonneg (K 2 2)]

/-- One quarter of the pure Hessian energy absorbs the mixed Hessian
terms with a uniform loss of 26 times the squared norm of the tensor. -/
theorem normal_tensor_error_lower (a γ ω χ : ℝ) (K H : CovariantTensor)
    (D : SpatialIndex → CovariantTensor) (ha : |a| ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hχ : 0 ≤ χ) (hχ₁ : χ ≤ 1) (hK : ∀ i j, K i j = K j i) (hH : ∀ i j, H i j = H j i) :
    ω*directionalTensorError a γ χ D - axialCriticalEnergy χ H/4 - 26*tensorNormSq 1 K ≤
      normalTensorError a γ ω χ K H D := by
  let T := tensorErrorCoefficient a γ χ K
  let B := weightedNormalHessian χ H
  have hp (i k : SpatialIndex) : -(B i k)^2/8-2*(T i k)^2 ≤ T i k*B i k := by
    nlinarith only [sq_nonneg (B i k+4*T i k)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun k _ => hp i k
  simp only [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_neg_distrib,← Finset.mul_sum] at h
  rw [normal_tensor_error_eq a γ ω χ K H D hK hH]
  change _ ≤ (∑ i, ∑ k, T i k * B i k) + _
  have hc : (∑ i, ∑ k, (T i k)^2) ≤ _ := tensor_error_coefficient_square_bound a γ χ ha hγ hγ₁ hχ hχ₁ K
  have he : (∑ i, ∑ k, (B i k)^2) ≤ _ := weighted_hessian_square_le_twice_energy χ hχ hχ₁ H
  linarith only [h,hc,he]

private theorem abs_directional_tensor_error (a γ χ : ℝ) (D : SpatialIndex → CovariantTensor)
    (N : ℝ) (hN : ∀ i j k, |D i j k| ≤ N) (ha : |a| ≤ 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hχ : 0 ≤ χ) (hχ₁ : χ ≤ 1) :
    |directionalTensorError a γ χ D| ≤ 6*N := by
  have hn : 0 ≤ N := (abs_nonneg _).trans (hN 0 0 0)
  have hg : |γ| ≤ 1 := (abs_of_nonneg hγ).le.trans hγ₁
  have hc : |(γ-a)*χ| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg hχ]
    have hd : |γ-a| ≤ 2 := (abs_sub _ _).trans (by linarith only [hg,ha])
    calc |γ-a| * χ ≤ 2*1 := mul_le_mul hd hχ₁ hχ (by norm_num)
         _ = 2 := by ring
  have h₁ : |(γ-a)*χ*D 0 0 0| ≤ 2*N := by
    rw [abs_mul]; exact mul_le_mul hc (hN 0 0 0) (abs_nonneg _) (by norm_num)
  have h₂ : |a*(D 0 1 1+D 0 2 2)| ≤ 2*N := by
    rw [abs_mul]
    have h := (abs_add_le (D 0 1 1) (D 0 2 2)).trans (add_le_add (hN 0 1 1) (hN 0 2 2))
    linarith only [mul_le_mul ha h (abs_nonneg _) zero_le_one]
  have h₃ : |γ*(D 1 0 1+D 2 0 2)| ≤ 2*N := by
    rw [abs_mul]
    have h := (abs_add_le (D 1 0 1) (D 2 0 2)).trans (add_le_add (hN 1 0 1) (hN 2 0 2))
    linarith only [mul_le_mul hg h (abs_nonneg _) zero_le_one]
  unfold directionalTensorError
  exact (abs_add_le _ _).trans (by linarith only [abs_sub ((γ-a)*χ*D 0 0 0) (a*(D 0 1 1+D 0 2 2)),h₁,h₂,h₃])

/-- At a possible contact, the full normal-frame contraction dominates the
original scalar load under two explicit penalty margins. The margins are
independent of the Hessian and any continuity modulus of the fields. -/
theorem scalar_load_lt_normal_tensor_expression (K : CovariantTensor)
    (D : SpatialIndex → CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input)
    (haxis : ∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) (hK : ∀ i k, K i k = K k i)
    (hH : ∀ i k, j.2.2.2 i k = j.2.2.2 k i) (hcritical : heightCovector 1 scale hs j = 0)
    (a s δ τ ε size ρ P₀ P₁ Ric N forcing : ℝ) (ha : |a| ≤ 1)
    (hs₀ : 0 ≤ s) (hs₃ : s ≤ 3) (hδ : δ ≤ 1/8) (hτ : 0 ≤ τ)
    (penalty : ℝ → ℝ) (hpen : penalty 0 = 1) (hfloor : height 1 scale hs j = -ε)
    (hN : ∀ i k m, |D i k m| ≤ N) (htrace : traceValue 1 (a • K) scale hs j = forcing)
    (hρ : ρ+(27+2*profileSlope scale (-ε))*tensorNormSq 1 K+6*N < size*P₀)
    (hRic : profileSlope scale (-ε)*forcing^2/8-Ric ≤ size*P₁) :
    let H := sumTensor 1 0 scale hs j
    let w := slopeVector 1 scale hs j
    let Fh := traceValue 1 0 scale hs j
    let d := (denominator 1 scale hs j)⁻¹
    let p := profileSlope scale (height 1 scale hs j)
    let χ := axialWeight p d
    let γ := max (1-s) 0
    scalarLoad 1 K scale hs s δ τ ε size ρ P₀ P₁ penalty j <
      conformalWeight 1 scale hs j*(criticalBochnerTensor H w Fh+
        normalTensorError a γ (w 0) χ K H D + (1-d)*Ric +
        τ*profileCapillarySlope scale (height 1 scale hs j) (slopeNormSq 1 j)) := by
  intro H w Fh d p χ γ
  let Q := quadratic 1 K scale hs j
  let Qh := quadratic 1 0 scale hs j
  let F := traceValue 1 K scale hs j
  let t := p*(1-d)
  let T := axialCriticalTrace χ K
  let U := tensorNormSq 1 K
  let cap := τ*profileCapillarySlope scale (height 1 scale hs j) (slopeNormSq 1 j)
  have hd : 0 < d := inv_pos.mpr (denominator_pos _ _ _ _)
  have hsl : (w 0)^2 = 1-d := orthonormal_axial_slope_square scale hs j haxis
  have hd₁ : d ≤ 1 := by linarith only [hsl,sq_nonneg (w 0)]
  have hw : |w 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hsl,hd,sq_nonneg (w 0+1),sq_nonneg (w 0-1)]
  have hp : 0 ≤ p := (profileSlope_bounds hs.le _).1
  have hχ := (axialWeight_pos hp hd hd₁).le
  have hχ₁ := axialWeight_le_one hp hd₁
  have hγ : 0 ≤ γ := le_max_right _ _
  have hγ₁ : γ ≤ 1 := max_le (by linarith) zero_le_one
  have ht : 0 ≤ t := mul_nonneg hp (sub_nonneg.mpr hd₁)
  have hH' := sumTensor_symmetric 1 0 scale hs j (by intros; rfl) hH
  have hU : 0 ≤ U := by change 0 ≤ tensorNormSq 1 K; rw [tensorNormSq_one]; positivity
  have hQ : 0 ≤ Q := by
    apply le_trans _ (orthonormal_axial_quadratic_controls_height K scale hs j haxis hK hH)
    positivity
  have hB := orthonormal_critical_bochner_controls_perturbed_energy K scale hs j haxis hK hH hcritical
  change Q/4-(1+t/4)*U-t*F^2/12 ≤ criticalBochnerTensor H w Fh at hB
  have hb := orthonormal_critical_bochner_lower 0 scale hs j haxis hH' hcritical
  change Qh/2-t*Fh^2/24 ≤ criticalBochnerTensor H w Fh at hb
  have he : Qh = axialCriticalEnergy χ H := by
    unfold Qh
    rw [quadratic_at_critical_height 1 0 scale hs j hcritical,orthonormal_axial_trace 0 scale hs j haxis]
    rfl
  have herr := normal_tensor_error_lower a γ (w 0) χ K H D ha hγ hγ₁ hχ hχ₁ hK hH'
  change _ - axialCriticalEnergy χ H/4-26*U ≤ _ at herr
  rw [← he] at herr
  have hdir : -(6*N) ≤ w 0*directionalTensorError a γ χ D := by
    have h := abs_directional_tensor_error a γ χ D N hN ha hγ hγ₁ hχ hχ₁
    have h' := mul_le_mul hw h (abs_nonneg _) zero_le_one
    exact (abs_le.mp (by simpa only [← abs_mul,one_mul] using h' : |w 0*directionalTensorError a γ χ D| ≤ 6*N)).1
  have hsum (b : ℝ) : traceValue 1 (b • K) scale hs j = b*T+Fh := by
    change _ = b*T+traceValue 1 0 scale hs j
    rw [orthonormal_axial_trace (b • K) scale hs j haxis,orthonormal_axial_trace 0 scale hs j haxis]
    simp [T,axialCriticalTrace,transverseTrace,sumTensor,χ,p,d]
    ring
  have hF : F = T+Fh := by simpa [F] using hsum 1
  have hforce : forcing = a*T+Fh := htrace.symm.trans (hsum a)
  have hT := axialCriticalTrace_square_le χ hχ hχ₁ K
  change T^2 ≤ 3*U at hT
  have ha' : |1-a| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith only [ha])
  have hFh : Fh^2 ≤ 2*forcing^2+6*U := by
    rw [show Fh = forcing-a*T by linarith only [hforce]]
    nlinarith only [sq_nonneg (forcing+a*T),mul_sq_le a T 1 ha,hT]
  have hF' : F^2 ≤ 2*forcing^2+24*U := by
    rw [show F = forcing+(1-a)*T by linarith only [hF,hforce]]
    nlinarith only [sq_nonneg (forcing-(1-a)*T),mul_sq_le (1-a) T 2 ha',hT]
  have hcap : 0 ≤ cap := mul_nonneg hτ
    (div_nonneg (mul_nonneg (profileLapse_pos _ _).le (le_max_left _ _)) (Real.sqrt_nonneg _))
  have hpF : p = profileSlope scale (-ε) := by simp only [p,hfloor]
  rw [← hpF] at hρ hRic
  have htU : t*U ≤ p*U := by
    apply mul_le_mul_of_nonneg_right _ hU
    change p*(1-d) ≤ p
    nlinarith only [mul_nonneg hp hd.le]
  have hcomp : δ*Q+ρ+δ*cap-size*(P₀+(1-d)*P₁) <
      criticalBochnerTensor H w Fh + normalTensorError a γ (w 0) χ K H D + (1-d)*Ric + cap := by
    have hbudget := mul_le_mul_of_nonneg_right hRic (sub_nonneg.mpr hd₁)
    change ρ+(27+2*p)*U+6*N < size*P₀ at hρ
    have hsurplus : 0 ≤ p*U := mul_nonneg hp hU
    nlinarith only [hB,hb,herr,hdir,mul_le_mul_of_nonneg_left hFh ht,
      mul_le_mul_of_nonneg_left hF' ht,hbudget,hρ,htU,hU,hsurplus,
      mul_le_mul_of_nonneg_right hδ hQ,mul_le_mul_of_nonneg_right (hδ.trans (by norm_num : (1:ℝ)/8≤1)) hcap,
      show t*forcing^2 = p*(1-d)*forcing^2 from rfl]
  have hu : 0 < conformalWeight 1 scale hs j := by
    rw [conformalWeight_eq_prescribed_exponential]
    exact mul_pos (profileLapse_pos _ _) (Real.exp_pos _)
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left hcomp hu)
  unfold scalarLoad
  rw [min_eq_left (by linarith : 1 ≤ 4-s),
    show penalty (scale*(height 1 scale hs j+ε)) = 1 by simp [hfloor,hpen]]
  dsimp only [Q,cap,profileCapillarySlope,profileRootDenominator,d,denominator]
  ring

end JSPPenrose.FixedProfileJet
