module

public import JSPPenrose.EuclideanTwoPointContact
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
The full Euclidean two-point Hessian comparison in independent endpoint
directions. The distance derivatives are computed from the actual norm.
-/

@[expose] public section

namespace JSPPenrose.EuclideanJointContact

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

private theorem second_translate (f : E → ℝ) (x v : E) :
    fderiv ℝ (fderiv ℝ (fun z => f (x + z))) 0 v v =
      fderiv ℝ (fderiv ℝ f) x v v := by
  have h := congrArg
    (fun derivative : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ =>
      derivative (fun _ => v))
    (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) 2 x (0 : E))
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

private theorem norm_line_hasDerivAt (z u : E) (s : ℝ) (hz : z + s • u ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖z + t • u‖)
      (⟪z + s • u, u⟫_ℝ / ‖z + s • u‖) s := by
  have h := (norm_hasFDerivAt (z + s • u) hz).comp_hasDerivAt s
    (hasDerivAt_add_smul z u s)
  simpa only [Function.comp_def, smul_apply, innerSL_apply_apply,
    smul_eq_mul, div_eq_inv_mul] using h

private theorem norm_line_second (z u : E) (hz : z ≠ 0) :
    iteratedDeriv 2 (fun s : ℝ => ‖z + s • u‖) 0 =
      (‖u‖ ^ 2 - (⟪z, u⟫_ℝ / ‖z‖) ^ 2) / ‖z‖ := by
  let line : ℝ → E := fun s => z + s • u
  let radial : ℝ → ℝ := fun s => ‖line s‖
  let radialDerivative : ℝ → ℝ := fun s => ⟪line s, u⟫_ℝ / radial s
  have hline : HasDerivAt line u 0 := by simpa only [line] using hasDerivAt_add_smul z u 0
  have hnum : HasDerivAt (fun s => ⟪line s, u⟫_ℝ) (‖u‖ ^ 2) 0 := by
    simpa only [line, zero_smul, add_zero, inner_zero_right, zero_add,
      real_inner_self_eq_norm_sq] using hline.inner ℝ (hasDerivAt_const (0 : ℝ) u)
  have hradial : HasDerivAt radial (⟪z, u⟫_ℝ / ‖z‖) 0 := by
    simpa only [radial, line, zero_smul, add_zero] using
      norm_line_hasDerivAt z u 0 (by simpa only [zero_smul, add_zero] using hz)
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hquotient : HasDerivAt radialDerivative
      ((‖u‖ ^ 2 - (⟪z, u⟫_ℝ / ‖z‖) ^ 2) / ‖z‖) 0 := by
    have h := hnum.fun_div hradial (by simpa only [radial, line, zero_smul, add_zero] using hnorm)
    apply h.congr_deriv
    simp only [radial, line, zero_smul, add_zero]
    field_simp [hnorm]
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, line s ≠ 0 :=
    hline.continuousAt.eventually_ne (by simpa only [line, zero_smul, add_zero] using hz)
  have hderivative : deriv radial =ᶠ[𝓝 0] radialDerivative := by
    filter_upwards [hnear] with s hs
    exact (norm_line_hasDerivAt z u s hs).deriv
  have hsecond := (hquotient.congr_of_eventuallyEq hderivative).deriv
  calc
    iteratedDeriv 2 radial 0 = deriv (iteratedDeriv 1 radial) 0 :=
      congrFun (iteratedDeriv_succ (n := 1) (f := radial)) 0
    _ = (‖u‖ ^ 2 - (⟪z, u⟫_ℝ / ‖z‖) ^ 2) / ‖z‖ := by
      rw [iteratedDeriv_one]
      exact hsecond

private theorem radial_cost_second (psi : ℝ → ℝ) (z u : E) (hz : z ≠ 0)
    (hpsi : ContDiffAt ℝ 2 psi ‖z‖) :
    fderiv ℝ (fderiv ℝ (fun s : ℝ => psi ‖z + s • u‖)) 0 1 1 =
      fderiv ℝ (fderiv ℝ psi) ‖z‖ 1 1 * (⟪z, u⟫_ℝ / ‖z‖) ^ 2 +
        (deriv psi ‖z‖ / ‖z‖) * (‖u‖ ^ 2 - (⟪z, u⟫_ℝ / ‖z‖) ^ 2) := by
  let radial : ℝ → ℝ := fun s => ‖z + s • u‖
  have hradial : ContDiffAt ℝ 2 radial 0 := by
    apply (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).norm ℝ
    change z + (0 : ℝ) • u ≠ 0
    simpa only [zero_smul, add_zero] using hz
  have hpsi' : ContDiffAt ℝ 2 psi (radial 0) := by
    simpa only [radial, zero_smul, add_zero] using hpsi
  have hcomposition := iteratedDeriv_comp_two hpsi' hradial
  have hfirst : deriv radial 0 = ⟪z, u⟫_ℝ / ‖z‖ := by
    simpa only [radial, zero_smul, add_zero] using
      (norm_line_hasDerivAt z u 0 (by simpa only [zero_smul, add_zero] using hz)).deriv
  have hsecond : iteratedDeriv 2 radial 0 =
      (‖u‖ ^ 2 - (⟪z, u⟫_ℝ / ‖z‖) ^ 2) / ‖z‖ := norm_line_second z u hz
  rw [hfirst, hsecond] at hcomposition
  simp only [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply,
    Function.comp_def, radial, zero_smul, add_zero] at hcomposition
  rw [hcomposition]
  ring

/-- The actual Hessian comparison in arbitrary, independently chosen endpoint
directions. The axial and transverse distance contributions are explicit. -/
theorem joint_endpoint_hessian_bound
    (f : E → ℝ) (psi : ℝ → ℝ) (x y : E) (hne : x ≠ y)
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hpsi : ContDiffAt ℝ 2 psi ‖x - y‖)
    (hmaximum : IsLocalMax (fun p : E × E => f p.1 - f p.2 - psi ‖p.1 - p.2‖) (x, y))
    (v w : E) :
    let r : ℝ := ‖x - y‖
    let e : E := r⁻¹ • (x - y)
    fderiv ℝ (fderiv ℝ f) x v v - fderiv ℝ (fderiv ℝ f) y w w ≤
      fderiv ℝ (fderiv ℝ psi) r 1 1 * ⟪e, v - w⟫_ℝ ^ 2 +
        (deriv psi r / r) * (‖v - w‖ ^ 2 - ⟪e, v - w⟫_ℝ ^ 2) := by
  let z : E := x - y
  let u : E := v - w
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hfx' : ContDiffAt ℝ 2 f (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hfx
  have hfy' : ContDiffAt ℝ 2 f (y + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hfy
  have hleft : ContDiffAt ℝ 2 (fun s : ℝ => f (x + s • v)) 0 :=
    hfx'.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hright : ContDiffAt ℝ 2 (fun s : ℝ => f (y + s • w)) 0 :=
    hfy'.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hnorm : ContDiffAt ℝ 2 (fun s : ℝ => ‖z + s • u‖) 0 := by
    apply (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).norm ℝ
    change z + (0 : ℝ) • u ≠ 0
    simpa only [zero_smul, add_zero] using hz
  have hpsi' : ContDiffAt ℝ 2 psi ‖z + (0 : ℝ) • u‖ := by
    simpa only [z, zero_smul, add_zero] using hpsi
  have hcost : ContDiffAt ℝ 2 (fun s : ℝ => psi ‖z + s • u‖) 0 := hpsi'.comp 0 hnorm
  have hmaximum' : IsLocalMax
      (fun p : E × E => f p.1 - f p.2 - psi ‖p.1 - p.2‖)
      ((fun s : ℝ => (x + s • v, y + s • w)) 0) := by
    simpa only [zero_smul, add_zero] using hmaximum
  have hlineMax : IsLocalMax
      (fun s : ℝ => f (x + s • v) - f (y + s • w) - psi ‖z + s • u‖) 0 := by
    have h := hmaximum'.comp_continuous (g := fun s : ℝ => (x + s • v, y + s • w))
      (by fun_prop : ContinuousAt (fun s : ℝ => (x + s • v, y + s • w)) 0)
    have hdisplacement (s : ℝ) : x + s • v - (y + s • w) = z + s • u := by
      simp only [z, u, smul_sub]
      abel
    simpa only [Function.comp_def, hdisplacement] using h
  have hbound := hlineMax.fderiv_fderiv_nonpos ((hleft.sub hright).sub hcost) (1 : ℝ)
  rw [second_sub (hleft.sub hright) hcost 1, second_sub hleft hright 1,
    second_affine_line f x v hfx, second_affine_line f y w hfy,
    radial_cost_second psi z u hz hpsi] at hbound
  have haxis : ⟪‖x - y‖⁻¹ • (x - y), v - w⟫_ℝ = ⟪z, u⟫_ℝ / ‖z‖ := by
    simp only [z, u, real_inner_smul_left, div_eq_inv_mul]
  change fderiv ℝ (fderiv ℝ f) x v v - fderiv ℝ (fderiv ℝ f) y w w ≤
    fderiv ℝ (fderiv ℝ psi) ‖x - y‖ 1 1 * ⟪‖x - y‖⁻¹ • (x - y), v - w⟫_ℝ ^ 2 +
      (deriv psi ‖x - y‖ / ‖x - y‖) *
        (‖v - w‖ ^ 2 - ⟪‖x - y‖⁻¹ • (x - y), v - w⟫_ℝ ^ 2)
  rw [haxis]
  linarith

/-- Substitution of the logarithmic second derivative in the joint bound. -/
theorem joint_endpoint_logarithmic_bound
    (f : E → ℝ) (psi : ℝ → ℝ) (x y : E) (hne : x ≠ y)
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hpsi : ContDiffAt ℝ 2 psi ‖x - y‖)
    (hmaximum : IsLocalMax (fun p : E × E => f p.1 - f p.2 - psi ‖p.1 - p.2‖) (x, y))
    (k : ℝ) (hlogarithmic : fderiv ℝ (fderiv ℝ psi) ‖x - y‖ 1 1 =
      -k * (deriv psi ‖x - y‖) ^ 2) (v w : E) :
    let r : ℝ := ‖x - y‖
    let q : ℝ := deriv psi r
    let e : E := r⁻¹ • (x - y)
    fderiv ℝ (fderiv ℝ f) x v v - fderiv ℝ (fderiv ℝ f) y w w ≤
      -k * q ^ 2 * ⟪e, v - w⟫_ℝ ^ 2 +
        (q / r) * (‖v - w‖ ^ 2 - ⟪e, v - w⟫_ℝ ^ 2) := by
  simpa only [hlogarithmic] using joint_endpoint_hessian_bound f psi x y hne hfx hfy hpsi hmaximum v w

end

end JSPPenrose.EuclideanJointContact
