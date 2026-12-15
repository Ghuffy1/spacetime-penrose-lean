import FirstLogNormal
import JSPPenrose.LevelSetMeanCurvature

/-! Intrinsic divergence of the actual logarithmic comparison field
along the regular level sets of a defining function. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter Manifold CoupledWarp
open scoped Topology Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

private theorem normal_scalar_divergence (data : SmoothInitialData M) (N : SpatialVectorField M)
    (Z t : M → ℝ) (n : ℝ) (hn : 0 < n) (ν : ℝ) (x : M)
    (hN : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun q => TotalSpace.mk' SpatialPoint q (N q)) x)
    (hZ : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) Z x) (ht : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) t x) :
    let F := scalarFlux (profileLapse n) (profileHeight (V := ℝ) n hn)
    let a := fun q => F (Z q,t q) + ν*t q
    MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) a x ∧
      data.vectorDivergence (a • N) x = a x * data.vectorDivergence N x +
        fderiv ℝ F (Z x,t x) (mvfderiv (I := 𝓡∂ 3) Z x (N x),mvfderiv (I := 𝓡∂ 3) t x (N x)) +
        ν * mvfderiv (I := 𝓡∂ 3) t x (N x) := by
  intro F a
  let pair := fun q => (Z q,t q)
  have hp : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ×ℝ) pair x :=
    (mdifferentiableAt_prod_module_iff pair).mpr ⟨hZ,ht⟩
  have hF := (hasFDerivAt_scalarFlux (profileLapse n) (profileLapse_contDiff n) (profileLapse_pos n)
    (profileLapse_monotone hn.le) (profileHeight n hn) (profileHeight_equation n hn) (pair x)).differentiableAt
  have cf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (F ∘ pair) x := hF.mdifferentiableAt.comp x hp
  have cv : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun q => ν*t q) x := mdifferentiableAt_const.mul ht
  have ca : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) a x := cf.add cv
  refine ⟨ca, ?_⟩
  rw [data.vectorDivergence_smul ca hN]
  have chain : mvfderiv (I := 𝓡∂ 3) (F ∘ pair) x (N x) = fderiv ℝ F (pair x)
      (mvfderiv (I := 𝓡∂ 3) Z x (N x),mvfderiv (I := 𝓡∂ 3) t x (N x)) := by
    rw [mvfderiv_comp_apply x hF.mdifferentiableAt hp, mvfderiv_eq_fderiv]
    congr 1
    unfold pair mvfderiv
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prodMk hZ ht]
    rfl
  change a x * data.vectorDivergence N x + mvfderiv (I := 𝓡∂ 3) (fun q => (F ∘ pair) q + ν*t q) x (N x) = _
  rw [mvfderiv_fun_add cf cv, add_apply, chain,
    mvfderiv_fun_mul (f := fun _ => ν) (g := t) mdifferentiableAt_const ht]
  simp only [mvfderiv_const, smul_zero, add_zero, zero_add, smul_apply, smul_eq_mul]
  ring

private theorem physical_log_normal_value (data : SmoothInitialData M) (d Z : M → ℝ)
    (hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d) (n : ℝ) (hn : 0 < n) (a k ν : ℝ)
    (ha : 0 < a) (hk : 0 < k) (x : M) (arg : 0 < 1+a*d x) (regular : 0 < data.tangentNorm x (data.gradient d x)) :
    let g := fun q => Real.log (1+a*d q)/k
    let s := a/(k*(1+a*d x))
    let t := s*data.tangentNorm x (data.gradient d x)
    let F := scalarFlux (profileLapse n) (profileHeight (V := ℝ) n hn)
    data.profileFlux n hn Z g x + ν • data.gradient g x =
      (F (Z x,t)+ν*t) • data.unitGradient d x := by
  intro g s t F
  have hs : 0 < s := div_pos ha (mul_pos hk arg)
  have ht : 0 < t := mul_pos hs regular
  have raw := ((((hasDerivAt_id (d x)).const_mul a).const_add 1).log arg.ne').div_const k
  simp only [id_eq,mul_one] at raw
  have grad : data.gradient g x = s • data.gradient d x := by
    rw [show g = (fun y : ℝ => Real.log (1+a*y)/k) ∘ d from rfl,
      data.gradient_scalar_composition d _ ((hd x).mdifferentiableAt (by simp)) raw.differentiableAt, raw.deriv]
    congr 1
    dsimp only [s]
    field_simp
  have norm : data.tangentNorm x (data.gradient g x) = t := by
    rw [grad, data.tangentNorm_smul, abs_of_pos hs]
  let w := CoupledWarp.fluxWeight (profileLapse n) (profileHeight n hn (Z x,t)) t
  have weight : data.profileWeight n hn Z g x = w := by
    simp only [SmoothInitialData.profileWeight, SmoothInitialData.profileHeight, norm, w, CoupledWarp.fluxWeight,
      heightDenominator,Real.norm_eq_abs,abs_of_pos ht]
  have eqF : F (Z x,t) = w*t := rfl
  rw [SmoothInitialData.profileFlux,weight,grad,eqF,SmoothInitialData.unitGradient,smul_smul,smul_smul,←add_smul,smul_smul]
  congr 1
  dsimp only [t]
  field_simp [regular.ne']
  <;> ring

theorem physical_logarithmic_divergence (data : SmoothInitialData M) (d Z : M → ℝ)
    (hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d) (n : ℝ) (hn : 0 < n) (a k ν : ℝ)
    (ha : 0 < a) (hk : 0 < k) (x : M) (arg : 0 < 1+a*d x)
    (reg : mvfderiv (I := 𝓡∂ 3) d x ≠ 0) (hZ : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) Z x) :
    let g := fun q => Real.log (1+a*d q)/k
    let N := data.unitGradient d
    let h := fun q => data.tangentNorm q (data.gradient d q)
    let s := fun q => a/(k*(1+a*d q))
    let t := fun q => s q*h q
    let F := scalarFlux (profileLapse n) (profileHeight (V := ℝ) n hn)
    let dt := -k*(t x)^2+s x*mvfderiv (I := 𝓡∂ 3) h x (N x)
    data.vectorDivergence (fun q => data.profileFlux n hn Z g q + ν • data.gradient g q) x =
      (F (Z x,t x)+ν*t x)*data.vectorDivergence N x +
        fderiv ℝ F (Z x,t x) (mvfderiv (I := 𝓡∂ 3) Z x (N x),dt) + ν*dt := by
  intro g N h s t F dt
  have hnorm := data.gradient_norm_pos reg
  have hnDiff := (data.unitGradient_smooth (hd x) reg).mdifferentiableAt (by simp)
  have hDiff := (data.gradientNorm_smoothAt (hd x) reg).mdifferentiableAt (by simp)
  let slope := fun y : ℝ => a/(k*(1+a*y))
  have inner := ((hasDerivAt_id (d x)).const_mul a).const_add 1
  have ds : HasDerivAt slope (-k*(s x)^2) (d x) := by
    apply ((hasDerivAt_const (d x) a).fun_div (inner.const_mul k) (mul_ne_zero hk.ne' arg.ne')).congr_deriv
    dsimp [s]
    field_simp [arg.ne',hk.ne']
    <;> ring
  have dd := (hd x).mdifferentiableAt (by simp)
  have sDiff : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) s x := ds.differentiableAt.mdifferentiableAt.comp x dd
  have dtDiff : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) t x := sDiff.mul hDiff
  have sdir : mvfderiv (I := 𝓡∂ 3) s x (N x) = (-k*(s x)^2)*h x := by
    change mvfderiv (I := 𝓡∂ 3) (slope ∘ d) x (N x) = _
    rw [mvfderiv_comp_apply x ds.differentiableAt.mdifferentiableAt dd, mvfderiv_eq_fderiv]
    change fderiv ℝ slope (d x) (mvfderiv (I := 𝓡∂ 3) d x (data.unitGradient d x)) = _
    rw [data.unitGradient_derivative reg,fderiv_eq_deriv_mul,ds.deriv]
  have derivT : mvfderiv (I := 𝓡∂ 3) t x (N x) = dt := by
    rw [show t = (fun q => s q*h q) from rfl, mvfderiv_fun_mul sDiff hDiff]
    simp only [add_apply,smul_apply,smul_eq_mul,sdir]
    dsimp only [dt,t]
    ring
  obtain ⟨coeff, div⟩ := normal_scalar_divergence data N Z t n hn ν x hnDiff hZ dtDiff
  let f := fun q => F (Z q,t q)+ν*t q
  have agree : (fun q => data.profileFlux n hn Z g q + ν • data.gradient g q) =ᶠ[𝓝 x] (f • N) := by
    have near : ∀ᶠ q in 𝓝 x, 0 < 1+a*d q :=
      (continuous_const.add (continuous_const.mul hd.continuous)).continuousAt (lt_mem_nhds arg)
    have gradNear : ∀ᶠ q in 𝓝 x, 0 < h q :=
      (data.gradientNorm_continuous d hd).continuousAt (lt_mem_nhds hnorm)
    filter_upwards [near, gradNear] with q hq hq'
    exact physical_log_normal_value data d Z hd n hn a k ν ha hk q hq hq'
  have rep := coeff.smul_section hnDiff
  have germs := data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (rep.congr_of_eventuallyEq (agree.mono fun q eq => congrArg (fun v => TotalSpace.mk' SpatialPoint q v) eq))
    rep (by simp) agree
  have same : data.vectorDivergence (fun q => data.profileFlux n hn Z g q + ν • data.gradient g q) x =
      data.vectorDivergence (f • N) x := by unfold SmoothInitialData.vectorDivergence; rw [germs]
  exact same.trans (by simpa only [derivT] using div)

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.CoupledWarp.logarithmic_normal_flux_upper
#print axioms JSPPenrose.FixedProfileJet.physical_logarithmic_divergence
