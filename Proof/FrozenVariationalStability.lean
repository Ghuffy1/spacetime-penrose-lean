
import EllipticPdes.Form.BilinearForm
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Quantitative dependence of coercive variational solutions on their form and load. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ClosedGraphVariational

noncomputable section

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_solution_difference_le
    (firstForm secondForm : H →L[ℝ] H →L[ℝ] ℝ)
    (firstLoad secondLoad : H →L[ℝ] ℝ) (first second : H)
    (coercivity : ℝ) (hcoercivity : 0 < coercivity)
    (hcoercive : ∀ value : H, coercivity * ‖value‖ * ‖value‖ ≤ firstForm value value)
    (hfirst : ∀ test : H, firstForm first test = firstLoad test)
    (hsecond : ∀ test : H, secondForm second test = secondLoad test) :
    ‖first - second‖ ≤ coercivity⁻¹ *
      (‖firstLoad - secondLoad‖ + ‖secondForm - firstForm‖ * ‖second‖) := by
  let residual := firstLoad - secondLoad + (secondForm - firstForm) second
  have hequation (test : H) : firstForm (first - second) test = residual test := by
    simp only [residual, map_sub, sub_apply,
      add_apply, hfirst, hsecond]
    ring
  have hbound := EllipticPdes.norm_weak_solution_le hcoercivity hcoercive hequation
  have hresidual : ‖residual‖ ≤ ‖firstLoad - secondLoad‖ + ‖secondForm - firstForm‖ * ‖second‖ :=
    (norm_add_le _ _).trans (add_le_add_right ((secondForm - firstForm).le_opNorm second) _)
  exact hbound.trans (mul_le_mul_of_nonneg_left hresidual (inv_nonneg.mpr hcoercivity.le))

theorem coercivity_of_norm_sub_le
    (form referenceForm : H →L[ℝ] H →L[ℝ] ℝ) (coercivity : ℝ)
    (hreference : ∀ value : H, coercivity * ‖value‖ * ‖value‖ ≤ referenceForm value value)
    (hclose : ‖form - referenceForm‖ ≤ coercivity / 2) :
    ∀ value : H, (coercivity / 2) * ‖value‖ * ‖value‖ ≤ form value value := by
  intro value
  have hnorm := (((form - referenceForm) value).le_opNorm value).trans
    (mul_le_mul_of_nonneg_right ((form - referenceForm).le_opNorm value) (norm_nonneg value))
  have hdifference : |form value value - referenceForm value value| ≤
      ‖form - referenceForm‖ * ‖value‖ * ‖value‖ := by
    simpa only [sub_apply, Real.norm_eq_abs] using hnorm
  have herror := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hclose (norm_nonneg value)) (norm_nonneg value)
  have hlower := neg_le_abs (form value value - referenceForm value value)
  have hcoercive := hreference value
  linarith

/-- Strong solution convergence from operator norm differences and coercivity
of the single limiting form. -/
theorem solution_tendsto_of_norm_differences {I : Type*} (l : Filter I)
    (A : I → H →L[ℝ] H →L[ℝ] ℝ) (A₀ : H →L[ℝ] H →L[ℝ] ℝ)
    (L : I → H →L[ℝ] ℝ) (L₀ : H →L[ℝ] ℝ) (u : I → H) (v : H) (coercive : IsCoercive A₀)
    (eqU : ∀ i t, A i (u i) t = L i t) (eqV : ∀ t, A₀ v t = L₀ t)
    (hA : Tendsto (fun i => ‖A i-A₀‖) l (𝓝 0)) (hL : Tendsto (fun i => ‖L i-L₀‖) l (𝓝 0)) :
    Tendsto u l (𝓝 v) := by
  obtain ⟨c,hc,est⟩ := coercive
  have close : ∀ᶠ i in l, ‖A i-A₀‖ ≤ c/2 := (hA.eventually (gt_mem_nhds (half_pos hc))).mono fun i hi => hi.le
  have bound : ∀ᶠ i in l, ‖u i-v‖ ≤ (c/2)⁻¹*(‖L i-L₀‖ + ‖A i-A₀‖*‖v‖) := by
    filter_upwards [close] with i hi
    have bound := norm_solution_difference_le (A i) A₀ (L i) L₀ (u i) v (c/2) (half_pos hc)
      (coercivity_of_norm_sub_le (A i) A₀ c est hi) (eqU i) eqV
    rwa [norm_sub_rev A₀ (A i)] at bound
  have small : Tendsto (fun i => (c/2)⁻¹*(‖L i-L₀‖+‖A i-A₀‖*‖v‖)) l (𝓝 0) := by
    simpa only [zero_mul,zero_add,mul_zero] using tendsto_const_nhds.mul (hL.add (hA.mul tendsto_const_nhds))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) bound small)

private theorem norm_sub_le_of_actions (A B : H →L[ℝ] H →L[ℝ] ℝ) (k : ℝ) (hk : 0 ≤ k)
    (difference : ∀ v w, |A v w - B v w| ≤ k * ‖v‖ * ‖w‖) : ‖A-B‖ ≤ k := by
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hk (norm_nonneg v))
  intro w
  simpa only [sub_apply, Real.norm_eq_abs] using difference v w

theorem norm_solution_difference_of_actions
    (A B : H →L[ℝ] H →L[ℝ] ℝ) (L M : H →L[ℝ] ℝ) (u v : H) (c k : ℝ)
    (hc : 0 < c) (hk : 0 ≤ k) (coercive : ∀ t, c * ‖t‖ * ‖t‖ ≤ A t t)
    (eqU : ∀ t, A u t = L t) (eqV : ∀ t, B v t = M t)
    (difference : ∀ y z, |B y z - A y z| ≤ k * ‖y‖ * ‖z‖) :
    ‖u-v‖ ≤ c⁻¹ * (‖L-M‖ + k * ‖v‖) := by
  apply (norm_solution_difference_le A B L M u v c hc coercive eqU eqV).trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (norm_sub_le_of_actions B A k hk difference) (norm_nonneg v))

theorem solution_tendsto_of_action_differences {I : Type*} (l : Filter I)
    (A : I → H →L[ℝ] H →L[ℝ] ℝ) (A₀ : H →L[ℝ] H →L[ℝ] ℝ)
    (L : I → H →L[ℝ] ℝ) (L₀ : H →L[ℝ] ℝ) (u : I → H) (v : H) (coercive : IsCoercive A₀)
    (eqU : ∀ i t, A i (u i) t = L i t) (eqV : ∀ t, A₀ v t = L₀ t)
    (k : I → ℝ) (hk : ∀ i, 0 ≤ k i)
    (difference : ∀ i y z, |A i y z-A₀ y z| ≤ k i*‖y‖*‖z‖)
    (small : Tendsto k l (𝓝 0)) (hL : Tendsto (fun i => ‖L i-L₀‖) l (𝓝 0)) :
    Tendsto u l (𝓝 v) := by
  apply solution_tendsto_of_norm_differences l A A₀ L L₀ u v coercive eqU eqV _ hL
  exact squeeze_zero (fun i => (A i-A₀).opNorm_nonneg)
    (fun i => norm_sub_le_of_actions (A i) A₀ _ (hk i) (difference i)) small

end
end JSPPenrose.ClosedGraphVariational
