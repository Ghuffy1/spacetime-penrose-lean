module

public import JSPPenrose.SphereRegularity
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Identification of a classical radial derivative from compactly supported
integration-by-parts tests on a positive exterior interval.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

theorem contDiff_real_mul_of_support {test field : ℝ → ℝ} (htest : ContDiff ℝ 1 test)
    (hfield : ∀ x ∈ tsupport test, ContDiffAt ℝ 1 field x) :
    ContDiff ℝ 1 (fun x => test x * field x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport test
  · exact htest.contDiffAt.mul (hfield x hx)
  · have hzero : test =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hproduct : (fun y => test y * field y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hzero] with y hy
      simp only [hy, Pi.zero_apply, zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hproduct

theorem integrable_real_test_mul {test field : ℝ → ℝ} (htest : ContDiff ℝ 1 test)
    (hfield : ∀ x ∈ tsupport test, ContDiffAt ℝ 1 field x)
    (hcompact : HasCompactSupport test) :
    Integrable (fun x => test x * field x) (volume : Measure ℝ) :=
  (contDiff_real_mul_of_support htest hfield).continuous.integrable_of_hasCompactSupport
    hcompact.mul_right

theorem deriv_real_mul_of_support {test field : ℝ → ℝ} (htest : ContDiff ℝ 1 test)
    (hfield : ∀ x ∈ tsupport test, ContDiffAt ℝ 1 field x) (x : ℝ) :
    deriv (fun y => test y * field y) x = deriv test x * field x + test x * deriv field x := by
  by_cases hx : x ∈ tsupport test
  · exact deriv_mul (htest.differentiable one_ne_zero x)
      ((hfield x hx).differentiableAt one_ne_zero)
  · have hproduct : x ∉ tsupport (fun y => test y * field y) :=
      fun h => hx (tsupport_mul_subset_left (f := test) (g := field) h)
    rw [deriv_of_notMem_tsupport hproduct, deriv_of_notMem_tsupport hx,
      image_eq_zero_of_notMem_tsupport hx]
    ring

theorem integral_test_deriv_mul {test field : ℝ → ℝ} (htest : ContDiff ℝ 1 test)
    (hfield : ∀ x ∈ tsupport test, ContDiffAt ℝ 1 field x)
    (hcompact : HasCompactSupport test) (hzero : test 0 = 0) :
    (∫ x in Ioi (0 : ℝ), deriv test x * field x + test x * deriv field x) = 0 := by
  have hproduct := contDiff_real_mul_of_support htest hfield
  have hproductSupport : HasCompactSupport (fun x => test x * field x) := hcompact.mul_right
  have hIBP := HasCompactSupport.integral_Ioi_deriv_eq hproduct hproductSupport 0
  calc
    _ = ∫ x in Ioi (0 : ℝ), deriv (fun y => test y * field y) x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      exact (deriv_real_mul_of_support htest hfield x).symm
    _ = 0 := by simpa only [hzero, zero_mul, neg_zero] using hIBP

theorem deriv_eq_of_radial_weak_identity {flux divergence : ℝ → ℝ} {radius : ℝ}
    (hradius : 0 ≤ radius) (hflux : ContDiffOn ℝ ∞ flux (Ioi radius))
    (hdivergence : ContDiffOn ℝ ∞ divergence (Ioi radius))
    (hweak : ∀ test : ℝ → ℝ, ContDiff ℝ 1 test → HasCompactSupport test →
      tsupport test ⊆ Ioi radius →
      (∫ r in Ioi (0 : ℝ), deriv test r * flux r + test r * divergence r) = 0) :
    ∀ r : ℝ, radius < r → deriv flux r = divergence r := by
  have hderivative : ContDiffOn ℝ ∞ (deriv flux) (Ioi radius) :=
    hflux.deriv_of_isOpen isOpen_Ioi (by simp)
  have hcontinuous : ContinuousOn (fun r => divergence r - deriv flux r) (Ioi radius) :=
    hdivergence.continuousOn.sub hderivative.continuousOn
  have hae : ∀ᵐ r : ℝ, r ∈ Ioi radius → divergence r - deriv flux r = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcontinuous.locallyIntegrableOn measurableSet_Ioi)
    intro test htest hcompact hsupport
    have htestOne : ContDiff ℝ 1 test := htest.of_le (by simp)
    have htestDeriv : ContDiff ℝ ∞ (deriv test) := htest.deriv'
    have hlocalFlux (r : ℝ) (hr : r ∈ tsupport test) : ContDiffAt ℝ 1 flux r :=
      ((hflux r (hsupport hr)).contDiffAt (isOpen_Ioi.mem_nhds (hsupport hr))).of_le (by simp)
    have hlocalDivergence (r : ℝ) (hr : r ∈ tsupport test) :
        ContDiffAt ℝ 1 divergence r :=
      ((hdivergence r (hsupport hr)).contDiffAt (isOpen_Ioi.mem_nhds (hsupport hr))).of_le
        (by simp)
    have hlocalDerivative (r : ℝ) (hr : r ∈ tsupport test) :
        ContDiffAt ℝ 1 (deriv flux) r :=
      ((hderivative r (hsupport hr)).contDiffAt (isOpen_Ioi.mem_nhds (hsupport hr))).of_le
        (by simp)
    have hintFirst := integrable_real_test_mul (htestDeriv.of_le (by simp))
      (fun r hr => hlocalFlux r (tsupport_deriv_subset hr)) hcompact.deriv
    have hintSecond := integrable_real_test_mul htestOne hlocalDivergence hcompact
    have hintThird := integrable_real_test_mul htestOne hlocalDerivative hcompact
    have hzero : test 0 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact (not_lt_of_ge hradius) (hsupport h)
    have hIBP := integral_test_deriv_mul htestOne hlocalFlux hcompact hzero
    have hidentity : (∫ r in Ioi (0 : ℝ), test r * (divergence r - deriv flux r)) = 0 := by
      calc
        _ = ∫ r in Ioi (0 : ℝ),
            (deriv test r * flux r + test r * divergence r) -
              (deriv test r * flux r + test r * deriv flux r) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro r _
          ring
        _ = (∫ r in Ioi (0 : ℝ), deriv test r * flux r + test r * divergence r) -
            (∫ r in Ioi (0 : ℝ), deriv test r * flux r + test r * deriv flux r) := by
          exact integral_sub (hintFirst.add hintSecond).integrableOn
            (hintFirst.add hintThird).integrableOn
        _ = 0 := by rw [hweak test htestOne hcompact hsupport, hIBP, sub_self]
    change (∫ r, test r * (divergence r - deriv flux r)) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
      (fun r hr => ?_)]
    · exact hidentity
    · have hout : r ∉ tsupport test := fun h => hr (hradius.trans_lt (hsupport h))
      rw [image_eq_zero_of_notMem_tsupport hout, zero_mul]
  have haeRestricted : (fun r => divergence r - deriv flux r) =ᵐ[volume.restrict (Ioi radius)]
      (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioi] with r h hr
    exact h hr
  have hpointwise := Measure.eqOn_open_of_ae_eq haeRestricted isOpen_Ioi hcontinuous continuousOn_const
  intro r hr
  exact (sub_eq_zero.mp (hpointwise hr)).symm

end

end JSPPenrose
