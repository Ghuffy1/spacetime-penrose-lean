import FirstLogRadial
import JSPPenrose.AmbientVectorGreenAlgebra

/-! The full normal-coordinate expression for the viscous logarithmic
barrier. Rates are chosen before the gradient size and the viscosity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.CoupledWarp
open scoped RealInnerProductSpace

private theorem scalar_radial_partials (n : ℝ) (hn : 0 < n) (z t : ℝ) (ht : 0 < t) :
    let F := scalarFlux (profileLapse n) (profileHeight (V := ℝ) n hn)
    let D := fderiv ℝ F (z,t)
    let w := fluxWeight (profileLapse n) (profileHeight n hn (z,t)) t
    let a := axialCoefficient (profileLapse n) (profileHeight n hn (z,t)) t
    |F (z,t)| ≤ 1 ∧ |D (1,0)| ≤ n ∧ D (0,1) = w*a ∧ 0 ≤ w*a ∧ w*a*t ≤ 1 := by
  intro F D w a
  let L := profileLapse n
  let H := profileHeight (V := ℝ) n hn
  have pos := profileLapse_pos n
  have mon := profileLapse_monotone hn.le
  have hF := (hasFDerivAt_scalarFlux L (profileLapse_contDiff n) pos mon H (profileHeight_equation n hn) (z,t)).differentiableAt
  have zchain := hF.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z t))
  have zpart := hasDerivAt_scalarFlux_value L (profileLapse_contDiff n) pos mon H (profileHeight_equation n hn) z t
  have zd : D (1,0) = (logarithmicSlope L (H (z,t))*a) * F (z,t) := by
    exact zchain.unique zpart
  have tchain := hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
  have tpart := hasFDerivAt_scalarFlux_slope L (profileLapse_contDiff n) pos mon H (profileHeight_equation n hn) z t
  have td : D (0,1) = w * coupledPrincipal L (H (z,t)) t 1 := tchain.unique tpart.hasDerivAt
  have axial := coupledPrincipal_slope L pos mon (H (z,t)) t
  have a1 :  coupledPrincipal L (H (z,t)) t 1 = a := by
    have identity := map_smul (coupledPrincipal L (H (z,t)) t) t (1:ℝ)
    simp only [smul_eq_mul, mul_one, axial] at identity
    change a*t = t*(coupledPrincipal L (H (z,t)) t 1) at identity
    exact (mul_left_cancel₀ ht.ne' (by linarith only [identity] : t * (coupledPrincipal L (H (z,t)) t 1) = t * a))
  have av : 0 ≤ a := (axialCoefficient_pos L pos mon _ _).le
  have amax : a ≤ 1 := axialCoefficient_le_one L pos mon _ _
  have wp : 0 ≤ w := (fluxWeight_pos L pos _ _).le
  have size : |F (z,t)| ≤ 1 := normalizedSlope_norm_le_one L pos (H (z,t)) t
  have raw : F (z,t) = w*t := rfl
  have rz := profileSlope_bounds hn.le (H (z,t))
  have slope : 0 ≤ logarithmicSlope L (H (z,t)) ∧ logarithmicSlope L (H (z,t)) ≤ n := by
    simpa only [L,logarithmicSlope_profileLapse] using rz
  refine ⟨size, ?_, td.trans (congrArg (fun b : ℝ => w*b) a1), mul_nonneg wp av, ?_⟩
  · rw [zd,abs_mul,abs_of_nonneg (mul_nonneg slope.1 av)]
    simpa only [mul_one] using mul_le_mul (mul_le_mul slope.2 amax av hn.le) size
      (abs_nonneg _) (mul_nonneg hn.le zero_le_one)
  · have bounded : w*t ≤ 1 := (le_abs_self _).trans (raw ▸ size)
    calc
      w*a*t = (w*t)*a := by ring
      _ ≤ 1*1 := mul_le_mul bounded amax av zero_le_one
      _ = 1 := one_mul _

/-- The coefficient multiplying the unit normal is F(Z,t)+νt, where t=s|∇d|.
Here P, U and E bound the divergence of that normal and the directional
derivatives of Z and |∇d|. The logarithmic profile has s'=-ks². -/
theorem logarithmic_normal_flux_upper (n m l P U E B : ℝ) (hn : 4 ≤ n)
    (hm : 0 ≤ m) (hl : 0 < l) (hP : 0 ≤ P) (hU : 0 ≤ U) (hE : 0 ≤ E) (hB : 0 ≤ B) :
    ∃ k > (0 : ℝ), ∀ z h s v u e ν : ℝ, |z| ≤ m → l ≤ h → 1 ≤ s →
      |v| ≤ P → |u| ≤ U → |e| ≤ E → 0 ≤ ν →
      let t := s*h
      let dt := -k*t^2+s*e
      let F := scalarFlux (profileLapse n) (profileHeight (V := ℝ) n (by linarith only [hn]))
      (F (z,t)+ν*t)*v + fderiv ℝ F (z,t) (u,dt) + ν*dt ≤ -B := by
  let C := (4/((4+n)*(1+Real.exp (8*m))))/(inverseFluxBound n m) * (l/(1+l))^2
  have hn' : 0 < n := by linarith
  have hc : 0 < C := by
    have := inverseFluxBound_pos n m
    dsimp only [C]
    positivity
  let k := (P+n*U+E/l+B+1)/C + (P+E/l)/l
  have hk : 0 < k := by dsimp [k]; positivity
  have kphys : P+n*U+E/l+B ≤ k*C := by
    have term := mul_nonneg (div_nonneg (add_nonneg hP (div_nonneg hE hl.le)) hl.le) hc.le
    dsimp only [k]
    rw [add_mul,div_mul_cancel₀ _ hc.ne']
    linarith only [term]
  have kvisc : P+E/l ≤ k*l := by
    dsimp only [k]
    rw [add_mul, div_mul_cancel₀ _ hl.ne']
    have term : 0 ≤ ((P+n*U+E/l+B+1)/C)*l := by positivity
    linarith only [term]
  refine ⟨k,hk,?_⟩
  intro z h s v u e ν hz hh hs hv hu he hν t dt F
  let D := fderiv ℝ F (z,t)
  let w := fluxWeight (profileLapse n) (profileHeight n hn' (z,t)) t
  let a := axialCoefficient (profileLapse n) (profileHeight n hn' (z,t)) t
  have hp : 0 < h := hl.trans_le hh
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have ht : l ≤ t := hh.trans (le_mul_of_one_le_left hp.le hs)
  have ht' := hl.trans_le ht
  obtain ⟨size, zpart, slope, wa, atMost⟩ := scalar_radial_partials n hn' z t ht'
  change |F (z,t)| ≤ 1 at size
  change |D (1,0)| ≤ n at zpart
  change D (0,1) = w*a at slope
  have radial := viscous_flux_radial_estimate n m l hn hm hl z hz t (by simpa [Real.norm_eq_abs,abs_of_pos ht'] using ht) 0 le_rfl
  have hgrad := hasFDerivAt_scalarFlux_slope (profileLapse n) (profileLapse_contDiff n)
    (profileLapse_pos n) (profileLapse_monotone hn'.le) (profileHeight n hn') (profileHeight_equation n hn') z t
  have ge : C ≤ w*a*t^2 := by
    dsimp only at radial
    simp only [zero_smul,zero_mul,add_zero,hgrad.fderiv,ContinuousLinearMap.smul_apply,
      coupledPrincipal_slope _ (profileLapse_pos n) (profileLapse_monotone hn'.le),
      Real.inner_apply,smul_eq_mul] at radial
    change C ≤ (w*(a*t))*t at radial
    nlinarith only [radial]
  have split : D (u,dt) = u * D (1,0) + dt*(w*a) := by
    rw [show (u,dt) = u • ((1,0):ℝ×ℝ) + dt • (0,1) by ext <;> simp,
      map_add,map_smul,map_smul,slope,smul_eq_mul,smul_eq_mul]
  have fv : F (z,t)*v ≤ P := (le_abs_self _).trans (by
    rw [abs_mul]; simpa only [one_mul] using mul_le_mul size hv (abs_nonneg _) zero_le_one)
  have zu : u*D (1,0) ≤ n*U := (le_abs_self _).trans (by
    rw [abs_mul,mul_comm]; exact mul_le_mul zpart hu (abs_nonneg _) hn'.le)
  have se : s*e ≤ t*(E/l) := by
    have rate : e ≤ h*(E/l) := (le_abs_self _).trans (he.trans (by
      calc E = l*(E/l) := by field_simp
           _ ≤ h*(E/l) := mul_le_mul_of_nonneg_right hh (div_nonneg hE hl.le)))
    simpa only [t,mul_assoc] using mul_le_mul_of_nonneg_left rate hs'.le
  have err : s*e*(w*a) ≤ E/l := calc
    _ ≤ (t*(E/l))*(w*a) := mul_le_mul_of_nonneg_right se wa
    _ = (w*a*t)*(E/l) := by ring
    _ ≤ 1*(E/l) := mul_le_mul_of_nonneg_right atMost (div_nonneg hE hl.le)
    _ = _ := one_mul _
  have visc : t*v+dt ≤ 0 := by
    have kt := kvisc.trans (mul_le_mul_of_nonneg_left ht hk.le)
    have term := mul_le_mul_of_nonneg_left kt ht'.le
    have divBound := mul_le_mul_of_nonneg_left ((le_abs_self v).trans hv) ht'.le
    dsimp only [dt]
    nlinarith only [term,se,divBound]
  change (F (z,t)+ν*t)*v + D (u,dt) + ν*dt ≤ -B
  rw [split]
  dsimp only [dt]
  nlinarith only [fv,zu,err,mul_le_mul_of_nonneg_left ge hk.le,kphys,
    mul_nonpos_of_nonneg_of_nonpos hν visc]

end JSPPenrose.CoupledWarp
#print axioms JSPPenrose.CoupledWarp.logarithmic_normal_flux_upper
