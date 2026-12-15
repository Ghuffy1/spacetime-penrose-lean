/-
Adapted for functions of bounded variation from EllipticPdes.Analysis.
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under the Apache 2.0 license. See third_party/elliptic-pde/LICENSE.
Modifications for the spacetime Penrose verification.
-/
import JSPPenrose.CutTransition
import EllipticPdes.Analysis.FrechetKolmogorov

/-! First derivatives in L¹ control the squared L² translation of bounded scalar functions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts.Euclidean
open EllipticPdes.Analysis EllipticPdes.Analysis.FrechetKolmogorov
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L" => EucL2 3
variable {f : V → ℝ} {A R M : ℝ} {S : Set L}

private theorem hasDerivAt_comp_segment (hf : ContDiff ℝ 1 f)
    (x h : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • h)) ((fderiv ℝ f (x + t • h)) h) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f (x + t • h)) (x + t • h) :=
    hf.differentiable_one.differentiableAt.hasFDerivAt
  exact hf'.comp_hasDerivAt t hline

/-- Continuity of the segment derivative `t ↦ (fderiv ℝ f (x + t • h)) h`. -/
private theorem continuous_segment_deriv (hf : ContDiff ℝ 1 f)
    (x h : V) :
    Continuous (fun t : ℝ => (fderiv ℝ f (x + t • h)) h) :=
  ((hf.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply continuous_const

/-- Fundamental theorem of calculus along the segment from `x` to `x + h`. -/
private theorem sub_translation_eq_integral (hf : ContDiff ℝ 1 f)
    (x h : V) :
    f (x + h) - f x = ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x + t • h)) h := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_comp_segment hf x h t)
        (continuous_segment_deriv hf x h).continuousOn.intervalIntegrable]
  simp

private theorem integrable_uncurry_segment (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (h : V) :
    Integrable (Function.uncurry fun (x : V) (t : ℝ) => ‖fderiv ℝ f (x + t • h)‖ * ‖h‖)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hc : Continuous (Function.uncurry fun (x : V) (t : ℝ) =>
        ‖fderiv ℝ f (x + t • h)‖ * ‖h‖) :=
    ((hf.continuous_fderiv (by norm_num)).comp (by fun_prop : Continuous
      fun p : V × ℝ => p.1 + p.2 • h)).norm.mul continuous_const
  obtain ⟨R, hR⟩ := (hfc.fderiv ℝ).isCompact.isBounded.subset_closedBall 0
  have hC : IsCompact (closedBall (0 : V) (R + ‖h‖) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  rw [← Measure.restrict_univ (μ := (volume : Measure V)), Measure.prod_restrict, ← IntegrableOn]
  refine (hc.locallyIntegrable.integrableOn_isCompact
    hC).of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) ?_
  rintro ⟨x, t⟩ ⟨⟨-, ht⟩, hxC⟩
  have hx : x + t • h ∉ tsupport (fderiv ℝ f) := fun hmem => hxC ⟨by
    have h1 : ‖x + t • h‖ ≤ R := by simpa using hR hmem
    have h2 : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    rw [mem_closedBall_zero_iff, ← add_sub_cancel_right x (t • h)]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2), Ioc_subset_Icc_self ht⟩
  simp [image_eq_zero_of_notMem_tsupport hx]


theorem shift (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hu : ∀ x, f x ∈ Icc (0:ℝ) 1) (h : V) :
    (∫ x, (f (x + h) - f x) ^ 2) ≤ (∫ x, ‖fderiv ℝ f x‖) * ‖h‖ := by
  let F := fun (x : V) (t : ℝ) => ‖fderiv ℝ f (x + t • h)‖ * ‖h‖
  have hi := integrable_uncurry_segment hf hc h
  have hs : Integrable (fun x => (f (x + h) - f x) ^ 2) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hf.continuous.comp (by fun_prop)).sub hf.continuous).pow 2
    exact (((hc.comp_homeomorph (Homeomorph.addRight h)).sub hc).comp_left
      (g := fun r : ℝ => r ^ 2) (by simp))
  calc
    _ ≤ ∫ x, ∫ t in Ioc (0:ℝ) 1, F x t := by
      refine integral_mono hs hi.integral_prod_left ?_
      intro x
      have he : |f (x+h) - f x| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hu x).1,(hu x).2,(hu (x+h)).1,(hu (x+h)).2]
      have hs' : (f (x+h) - f x) ^ 2 ≤ |f (x+h) - f x| := by
        nlinarith [sq_abs (f (x+h) - f x),abs_nonneg (f (x+h) - f x)]
      apply hs'.trans
      rw [← Real.norm_eq_abs,sub_translation_eq_integral hf x h,
        intervalIntegral.integral_of_le zero_le_one]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        ((continuous_segment_deriv hf x h).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (show Continuous (F x) from
          ((hf.continuous_fderiv (by norm_num)).comp
            (by fun_prop : Continuous fun t : ℝ => x + t • h)).norm.mul
            continuous_const).integrableOn_Ioc measurableSet_Ioc ?_)
      exact fun t _ => ContinuousLinearMap.le_opNorm _ _
    _ = ∫ t in Ioc (0:ℝ) 1, ∫ x, F x t := integral_integral_swap hi
    _ = _ := by
      simp only [F,integral_mul_const,integral_add_right_eq_self
        (μ:=volume) (fun x => ‖fderiv ℝ f x‖)]
      simp

end Robinson.Cuts.Euclidean
end JSPPenrose.FixedProfileJet.ExhaustionData
