module

public import JSPPenrose.FlatFaceHessian
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
Actual first and second derivative comparisons at a Euclidean two-point
maximum. Synchronous translations preserve the Euclidean distance exactly.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_hasFDerivAt (z : E) (hz : z ≠ 0) :
    HasFDerivAt (fun w : E => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hnorm)
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at h
  have hcoefficient : (1 / (2 * Real.sqrt (‖z‖ ^ 2))) •
      ((2 : ℝ) • innerSL ℝ z) = ‖z‖⁻¹ • innerSL ℝ z := by
    rw [Real.sqrt_sq (norm_nonneg z), smul_smul]
    congr 1
    field_simp [hnorm]
  rw [hcoefficient] at h
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h

private theorem second_sub {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : E) :
    fderiv ℝ (fderiv ℝ (fun z => f z - g z)) x v v =
      fderiv ℝ (fderiv ℝ f) x v v - fderiv ℝ (fderiv ℝ g) x v v := by
  have h := congrArg
    (fun derivative : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ =>
      derivative (fun _ => v)) (iteratedFDeriv_sub_apply hf hg)
  simpa +instances only [sub_apply, iteratedFDeriv_two_apply, Pi.sub_apply] using! h

private theorem second_constant (c : ℝ) (x v : E) :
    fderiv ℝ (fderiv ℝ (fun _ : E => c)) x v v = 0 := by
  have h : fderiv ℝ (fun _ : E => c) = fun _ => 0 := by
    funext y
    exact (hasFDerivAt_const c y).fderiv
  rw [h, (hasFDerivAt_const (0 : E →L[ℝ] ℝ) x).fderiv]
  rfl

private theorem second_translate (f : E → ℝ) (x v : E) :
    fderiv ℝ (fderiv ℝ (fun z => f (x + z))) 0 v v =
      fderiv ℝ (fderiv ℝ f) x v v := by
  have h := congrArg
    (fun derivative : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ =>
      derivative (fun _ => v)) (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) 2 x (0 : E))
  simpa only [iteratedFDeriv_two_apply, add_zero] using h

private theorem second_affine_line (f : E → ℝ) (x v : E)
    (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fderiv ℝ (fun s : ℝ => f (x + s • v))) 0 1 1 =
      fderiv ℝ (fderiv ℝ f) x v v := by
  let line : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ v
  have hf' : ContDiffAt ℝ 2 f (x + (0 : E)) := by simpa only [add_zero] using hf
  have htranslated : ContDiffAt ℝ 2 (fun z => f (x + z)) (line 0) := by
    simpa +instances only [map_zero, add_zero, Function.comp_apply, Pi.add_apply] using!
      hf'.comp (0 : E) (contDiffAt_const.add contDiffAt_id)
  have h := secondFDeriv_comp_linear line (fun z => f (x + z)) 0 1 1 htranslated
  simpa only [Function.comp_def, line, ContinuousLinearMap.toSpanSingleton_apply,
    zero_smul, one_smul, second_translate] using h

private theorem two_point_first_derivatives
    (f : E → ℝ) (psi : ℝ → ℝ) (x y : E) (hne : x ≠ y)
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hpsi : ContDiffAt ℝ 2 psi ‖x - y‖)
    (hmaximum : IsLocalMax (fun p : E × E => f p.1 - f p.2 - psi ‖p.1 - p.2‖) (x, y)) :
    ∀ v : E,
      fderiv ℝ f x v = deriv psi ‖x - y‖ * ⟪‖x - y‖⁻¹ • (x - y), v⟫_ℝ ∧
      fderiv ℝ f y v = deriv psi ‖x - y‖ * ⟪‖x - y‖⁻¹ • (x - y), v⟫_ℝ := by
  have hnorm := (norm_hasFDerivAt (x - y) (sub_ne_zero.mpr hne)).comp (x, y)
    ((hasFDerivAt_fst (𝕜 := ℝ)).sub hasFDerivAt_snd)
  have hmodulus := (hpsi.differentiableAt (by decide)).hasDerivAt.comp_hasFDerivAt (x, y) hnorm
  have hp : HasFDerivAt (@Prod.fst E E) (ContinuousLinearMap.fst ℝ E E) (x, y) := hasFDerivAt_fst
  have hq : HasFDerivAt (@Prod.snd E E) (ContinuousLinearMap.snd ℝ E E) (x, y) := hasFDerivAt_snd
  have hfirst := (hfx.differentiableAt (by decide)).hasFDerivAt.comp (x, y) hp
  have hsecond := (hfy.differentiableAt (by decide)).hasFDerivAt.comp (x, y) hq
  have hzero := hmaximum.hasFDerivAt_eq_zero ((hfirst.sub hsecond).sub hmodulus)
  intro v
  have hleft := congrArg (fun derivative : (E × E) →L[ℝ] ℝ => derivative (v, 0)) hzero
  have hright := congrArg (fun derivative : (E × E) →L[ℝ] ℝ => derivative (0, v)) hzero
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst, Prod.snd,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, map_zero,
    sub_zero, zero_sub, ContinuousLinearMap.map_neg, innerSL_apply_apply,
    smul_eq_mul, real_inner_smul_left] at hleft hright ⊢
  constructor <;> linarith

private theorem synchronous_hessian_comparison
    (f : E → ℝ) (psi : ℝ → ℝ) (x y : E)
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hmaximum : IsLocalMax (fun p : E × E => f p.1 - f p.2 - psi ‖p.1 - p.2‖) (x, y))
    (v : E) : fderiv ℝ (fderiv ℝ f) x v v ≤ fderiv ℝ (fderiv ℝ f) y v v := by
  have htranslatedMax : IsLocalMax
      (fun z : E => f (x + z) - f (y + z) - psi ‖x - y‖) 0 := by
    have hmaximum' : IsLocalMax
        (fun p : E × E => f p.1 - f p.2 - psi ‖p.1 - p.2‖)
        ((fun z : E => (x + z, y + z)) 0) := by
      simpa only [add_zero] using hmaximum
    have h := hmaximum'.comp_continuous (g := fun z : E => (x + z, y + z))
      (by fun_prop : ContinuousAt (fun z : E => (x + z, y + z)) 0)
    simpa only [Function.comp_def, add_zero, add_sub_add_right_eq_sub] using h
  have hx : ContDiffAt ℝ 2 (fun z : E => f (x + z)) 0 := by
    have hfx' : ContDiffAt ℝ 2 f (x + (0 : E)) := by simpa only [add_zero] using hfx
    simpa +instances only [Function.comp_apply, Pi.add_apply] using!
      hfx'.comp (0 : E) (contDiffAt_const.add contDiffAt_id)
  have hy : ContDiffAt ℝ 2 (fun z : E => f (y + z)) 0 := by
    have hfy' : ContDiffAt ℝ 2 f (y + (0 : E)) := by simpa only [add_zero] using hfy
    simpa +instances only [Function.comp_apply, Pi.add_apply] using!
      hfy'.comp (0 : E) (contDiffAt_const.add contDiffAt_id)
  have hnonpositive := htranslatedMax.fderiv_fderiv_nonpos ((hx.sub hy).sub contDiffAt_const) v
  rw [second_sub (hx.sub hy) contDiffAt_const v, second_sub hx hy v,
    second_translate, second_translate] at hnonpositive
  simpa +instances only [second_constant, sub_zero, sub_nonpos]
    using! hnonpositive

/-- A genuine two-point maximum supplies equal axial first derivatives,
synchronous Hessian order, and the two separate axial Hessian bounds. -/
theorem euclidean_two_point_contact
    (f : E → ℝ) (psi : ℝ → ℝ) (x y : E) (hne : x ≠ y)
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hpsi : ContDiffAt ℝ 2 psi ‖x - y‖)
    (hmaximum : IsLocalMax (fun p : E × E => f p.1 - f p.2 - psi ‖p.1 - p.2‖) (x, y)) :
    let e : E := ‖x - y‖⁻¹ • (x - y)
    ‖e‖ = 1 ∧
      (∀ v : E, fderiv ℝ f x v = deriv psi ‖x - y‖ * ⟪e, v⟫_ℝ ∧
        fderiv ℝ f y v = deriv psi ‖x - y‖ * ⟪e, v⟫_ℝ) ∧
      (∀ v : E, fderiv ℝ (fderiv ℝ f) x v v ≤ fderiv ℝ (fderiv ℝ f) y v v) ∧
      fderiv ℝ (fderiv ℝ f) x e e ≤ fderiv ℝ (fderiv ℝ psi) ‖x - y‖ 1 1 ∧
      -fderiv ℝ (fderiv ℝ psi) ‖x - y‖ 1 1 ≤ fderiv ℝ (fderiv ℝ f) y e e := by
  let r : ℝ := ‖x - y‖
  let e : E := r⁻¹ • (x - y)
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr hne)
  have hdisplacement : x - y = r • e := by simp [e, hr.ne']
  have hleftNorm : (fun s : ℝ => ‖x + s • e - y‖) =ᶠ[𝓝 0] (fun s => r + s) := by
    have hpositive : ∀ᶠ s : ℝ in 𝓝 0, 0 < r + s := by
      filter_upwards [Ioo_mem_nhds (a := -r) (b := r) (by linarith only [hr]) hr] with s hs
      linarith only [hs.1]
    filter_upwards [hpositive] with s hs
    have hvector : x + s • e - y = (r + s) • e := by rw [add_smul, ← hdisplacement]; abel
    rw [hvector, norm_smul, he, mul_one, Real.norm_of_nonneg hs.le]
  have hrightNorm : (fun s : ℝ => ‖x - (y + s • e)‖) =ᶠ[𝓝 0] (fun s => r - s) := by
    have hpositive : ∀ᶠ s : ℝ in 𝓝 0, 0 < r - s := by
      filter_upwards [Ioo_mem_nhds (a := -r) (b := r) (by linarith only [hr]) hr] with s hs
      linarith only [hs.2]
    filter_upwards [hpositive] with s hs
    have hvector : x - (y + s • e) = (r - s) • e := by rw [sub_smul, ← hdisplacement]; abel
    rw [hvector, norm_smul, he, mul_one, Real.norm_of_nonneg hs.le]
  have hleftSmooth : ContDiffAt ℝ 2 (fun s : ℝ => f (x + s • e)) 0 := by
    have hfx' : ContDiffAt ℝ 2 f (x + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using hfx
    simpa +instances only [zero_smul, add_zero, Function.comp_apply,
      Pi.add_apply, Pi.smul_apply] using!
      hfx'.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hrightSmooth : ContDiffAt ℝ 2 (fun s : ℝ => f (y + s • e)) 0 := by
    have hfy' : ContDiffAt ℝ 2 f (y + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using hfy
    simpa +instances only [zero_smul, add_zero, Function.comp_apply,
      Pi.add_apply, Pi.smul_apply] using!
      hfy'.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hpsiLeft : ContDiffAt ℝ 2 (fun s : ℝ => psi (r + s)) 0 := by
    have hpsi' : ContDiffAt ℝ 2 psi (r + 0) := by simpa only [r, add_zero] using hpsi
    simpa +instances only [Function.comp_apply, Pi.add_apply] using!
      hpsi'.comp 0 (contDiffAt_const.add contDiffAt_id)
  have hpsiRight : ContDiffAt ℝ 2 (fun s : ℝ => psi (r - s)) 0 := by
    have hpsi' : ContDiffAt ℝ 2 psi (r - 0) := by simpa only [r, sub_zero] using hpsi
    simpa +instances only [Function.comp_apply, Pi.sub_apply] using!
      hpsi'.comp 0 (contDiffAt_const.sub contDiffAt_id)
  have hleftMax : IsLocalMax (fun s : ℝ => f (x + s • e) - f y - psi (r + s)) 0 := by
    have hmaximum' : IsLocalMax
        (fun p : E × E => f p.1 - f p.2 - psi ‖p.1 - p.2‖)
        ((fun s : ℝ => (x + s • e, y)) 0) := by
      simpa only [zero_smul, add_zero] using hmaximum
    have h := hmaximum'.comp_continuous (g := fun s : ℝ => (x + s • e, y))
      (by fun_prop : ContinuousAt (fun s : ℝ => (x + s • e, y)) 0)
    have h' : IsLocalMax (fun s : ℝ => f (x + s • e) - f y - psi ‖x + s • e - y‖) 0 := by
      simpa only [Function.comp_def, zero_smul, add_zero] using h
    apply h'.congr
    filter_upwards [hleftNorm] with s hs
    rw [hs]
  have hrightMax : IsLocalMax (fun s : ℝ => f x - f (y + s • e) - psi (r - s)) 0 := by
    have hmaximum' : IsLocalMax
        (fun p : E × E => f p.1 - f p.2 - psi ‖p.1 - p.2‖)
        ((fun s : ℝ => (x, y + s • e)) 0) := by
      simpa only [zero_smul, add_zero] using hmaximum
    have h := hmaximum'.comp_continuous (g := fun s : ℝ => (x, y + s • e))
      (by fun_prop : ContinuousAt (fun s : ℝ => (x, y + s • e)) 0)
    have h' : IsLocalMax (fun s : ℝ => f x - f (y + s • e) - psi ‖x - (y + s • e)‖) 0 := by
      simpa only [Function.comp_def, zero_smul, add_zero] using h
    apply h'.congr
    filter_upwards [hrightNorm] with s hs
    rw [hs]
  have hleftSecond := hleftMax.fderiv_fderiv_nonpos
    ((hleftSmooth.sub contDiffAt_const).sub hpsiLeft) (1 : ℝ)
  rw [second_sub (hleftSmooth.sub contDiffAt_const) hpsiLeft 1,
    second_sub hleftSmooth contDiffAt_const 1, second_affine_line f x e hfx] at hleftSecond
  have hpsiLeftSecond : fderiv ℝ (fderiv ℝ (fun s : ℝ => psi (r + s))) 0 1 1 =
      fderiv ℝ (fderiv ℝ psi) r 1 1 := by
    simpa only [smul_eq_mul, mul_one] using second_affine_line psi r 1 hpsi
  rw [hpsiLeftSecond] at hleftSecond
  rw [second_constant, sub_zero] at hleftSecond
  have hrightSecond := hrightMax.fderiv_fderiv_nonpos
    ((contDiffAt_const.sub hrightSmooth).sub hpsiRight) (1 : ℝ)
  rw [second_sub (contDiffAt_const.sub hrightSmooth) hpsiRight 1,
    second_sub contDiffAt_const hrightSmooth 1, second_affine_line f y e hfy] at hrightSecond
  have hpsiRightSecond : fderiv ℝ (fderiv ℝ (fun s : ℝ => psi (r - s))) 0 1 1 =
      fderiv ℝ (fderiv ℝ psi) r 1 1 := by
    have h := second_affine_line psi r (-1) hpsi
    simpa only [smul_eq_mul, mul_neg_one, sub_eq_add_neg, map_neg,
      ContinuousLinearMap.neg_apply, neg_neg] using h
  rw [hpsiRightSecond] at hrightSecond
  rw [second_constant, zero_sub] at hrightSecond
  exact ⟨he, two_point_first_derivatives f psi x y hne hfx hfy hpsi hmaximum,
    synchronous_hessian_comparison f psi x y hfx hfy hmaximum,
    by linarith, by linarith⟩

/-- Finite transverse traces inherit the synchronous endpoint comparison. -/
theorem euclidean_two_point_trace_le {ι : Type*} [Fintype ι]
    (f : E → ℝ) (psi : ℝ → ℝ) (x y : E)
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hmaximum : IsLocalMax (fun p : E × E => f p.1 - f p.2 - psi ‖p.1 - p.2‖) (x, y))
    (directions : ι → E) :
    (∑ i, fderiv ℝ (fderiv ℝ f) x (directions i) (directions i)) ≤
      ∑ i, fderiv ℝ (fderiv ℝ f) y (directions i) (directions i) := by
  apply Finset.sum_le_sum
  intro i _
  exact synchronous_hessian_comparison f psi x y hfx hfy hmaximum (directions i)

end

end JSPPenrose
