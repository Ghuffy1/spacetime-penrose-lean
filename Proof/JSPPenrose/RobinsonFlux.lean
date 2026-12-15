import JSPPenrose.RobinsonBands

/-! The harmonic flux and the compactly supported Robinson identity on an open positive region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

variable {δ a b c s k : ℝ}

universe u
variable {X : Type u} [TopologicalSpace X]
variable [MeasurableSpace X] {R : Region X} {μ : Measure X}

/- Compact scalar tests suffice. No boundary flux, regularity of level sets, or
connectivity of the zero set is assumed. -/
lemma smooth_of_derivative {f g : ℝ → ℝ} (h : ∀ s, HasDerivAt f (g s) s)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ f := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (h x).differentiableAt, ?_⟩
  rwa [show deriv f = g from funext fun t => (h t).deriv]

lemma density_smooth (a δ : ℝ) : ContDiff ℝ ∞ (density a δ) :=
  (contDiff_infty_iff_deriv.mp (theta_smooth a δ)).2

lemma bend_smooth (δ : ℝ) : ContDiff ℝ ∞ (bend δ) :=
  (((contDiff_const.mul (density_smooth _ _)).sub
    (contDiff_const.mul (density_smooth _ _))).add
    (contDiff_const.mul (density_smooth _ _))).div_const _

structure Flux (R : Region X) (μ : Measure X) : Prop where
  harmonic : ∀ J J' : ℝ → ℝ, Banded J → (∀ s, HasDerivAt J (J' s) s) → ContDiff ℝ ∞ J' →
    (∫ x, J' (R.s x) * R.H x ∂μ) = 0
  robinson : ∀ T T' T'' : ℝ → ℝ, Banded T → (∀ s, HasDerivAt T (T' s) s) →
    (∀ s, HasDerivAt T' (T'' s) s) → ContDiff ℝ ∞ T'' →
    (∫ x, T (R.s x) * R.U x ∂μ) =
      ∫ x, (1 - R.s x) * T'' (R.s x) * R.Z x * R.H x ∂μ

namespace Region
variable [T2Space X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]

variable (R μ)

lemma integrate_test {f : ℝ → ℝ} (hf : Banded f) (hc : Continuous f)
    {g : X → ℝ} (hg : Continuous g) : Integrable (fun x => f (R.s x) * g x) μ :=
  ((hc.comp R.cs).mul hg).integrable_of_hasCompactSupport (R.support hf fun _ h => by
    simp [h])

def total : ℝ := ∫ x, density (1/3) (1/3) (R.s x) * R.H x ∂μ

omit [T2Space X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
lemma total_nonneg : 0 ≤ R.total μ :=
  integral_nonneg fun x => mul_nonneg (density_nonneg _ _ (by norm_num)) (R.H_nn x)

lemma density_int (ha : 0 < a) (hd : 0 < δ) (hb : a + δ < 1) :
    Integrable (fun x => density a δ (R.s x) * R.H x) μ :=
  R.integrate_test μ (banded_density ha hd hb) (density_cont _ _) R.cH

end Region

namespace Flux
variable [T2Space X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]

variable (F : Flux R μ)
include F

theorem density_total (ha : 0 < a) (hd : 0 < δ) (hb : a + δ < 1) :
    (∫ x, density a δ (R.s x) * R.H x ∂μ) = R.total μ := by
  have h := F.harmonic _ (fun s => density a δ s - density (1/3) (1/3) s)
    (banded_diff ha hd hb) (fun s => (theta_deriv _ _ _).sub (theta_deriv _ _ _))
    ((density_smooth _ _).sub (density_smooth _ _))
  simp only [sub_mul] at h
  rw [integral_sub (R.density_int μ ha hd hb)
    (R.density_int μ (by norm_num) (by norm_num) (by norm_num))] at h
  exact sub_eq_zero.mp h

theorem centered {T T' T'' : ℝ → ℝ} (h : Banded T)
    (h' : ∀ s, HasDerivAt T (T' s) s) (h'' : ∀ s, HasDerivAt T' (T'' s) s)
    (hc : ContDiff ℝ ∞ T'') (k : ℝ) :
    (∫ x, T (R.s x) * R.U x ∂μ) =
      ∫ x, (1 - R.s x) * T'' (R.s x) * (R.Z x - k) * R.H x ∂μ := by
  have h₁ := h.derivative h'
  have h₂ := h₁.derivative h''
  have h₃ : Banded (fun s => (1-s)*T' s + T s) :=
    h₁.combine h fun _ h₁ h₀ => by simp [h₁, h₀]
  have d₃ : ∀ s, HasDerivAt (fun y => (1-y)*T' y + T y) ((1-s)*T'' s) s := by
    intro s
    convert ((((hasDerivAt_id' s).const_sub 1).mul (h'' s)).add (h' s)) using 1
    ring
  have h₄ := F.harmonic _ _ h₃ d₃ ((contDiff_const.sub contDiff_id).mul hc)
  have h₅ := R.integrate_test μ (h₃.derivative d₃)
    ((continuous_const.sub continuous_id).mul hc.continuous) R.cH
  have h₆ : Integrable (fun x => (1-R.s x)*T'' (R.s x)*R.Z x*R.H x) μ :=
    ((((continuous_const.sub R.cs).mul (hc.continuous.comp R.cs)).mul R.cZ).mul R.cH
      ).integrable_of_hasCompactSupport (R.support h₂ fun _ ht => by simp [ht])
  rw [F.robinson _ _ _ h h' h'' hc]
  have eq : ∀ x, (1-R.s x)*T'' (R.s x)*(R.Z x-k)*R.H x =
      (1-R.s x)*T'' (R.s x)*R.Z x*R.H x - k*((1-R.s x)*T'' (R.s x)*R.H x) :=
    fun x => by ring
  simp_rw [eq]
  rw [integral_sub h₆ (h₅.const_mul k), integral_const_mul, h₄, mul_zero, sub_zero]

end Flux
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
