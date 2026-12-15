import JSPPenrose.StaticRegion

/-! Harmonicity and the two compact Green tests used in the Robinson formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open SmoothInitialData


namespace Static
variable (P : Static M)

variable {T T' T'' : ℝ → ℝ}

lemma harmonic_flux [SigmaCompactSpace M] (h : Banded T)
    (h' : ∀ s, HasDerivAt T (T' s) s) (hc : ContDiff ℝ ∞ T') :
    (∫ x, T' (P.s x) * P.H x ∂P.h.volume) = 0 := by
  have ht := (smooth_of_derivative h' hc).comp_contMDiff P.s_smooth
  have hk : HasCompactSupport (T ∘ P.s) := P.region.support h fun _ hz => hz
  have hg := (green P.h P.inside _ _ P.regular ht hk).2
  have he : P.h.scalarGreenIntegrand P.L (T ∘ P.s) = fun x => T' (P.s x) * P.H x := by
    funext x
    have hs := (h' _).comp (P.L x) ((hasDerivAt_id' (P.L x)).pow 2)
    have ha := P.test_deriv (x := x) hs (P.h.gradient P.L x)
    rw [P.L_self] at ha
    unfold scalarGreenIntegrand
    rw [P.harmonic, mul_zero, add_zero]
    refine ha.trans ?_
    dsimp [s,H]
    ring
  rwa [he] at hg

def first (T : ℝ → ℝ) : M → ℝ := alpha T ∘ P.L
def second (T T' : ℝ → ℝ) (x : M) : ℝ := (beta T T' ∘ P.L) x * P.E x

lemma first_reg (ht : ContDiff ℝ ∞ T) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (P.first T) :=
  (ht.comp_contMDiff P.s_smooth).div₀ (P.regular.mul (P.d_smooth.pow 3))
    (fun x => mul_ne_zero (P.positive x).ne' (pow_ne_zero _ (P.d_pos x).ne'))

lemma beta_reg (ht : ContDiff ℝ ∞ T) (ht' : ContDiff ℝ ∞ T') :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (beta T T' ∘ P.L) :=
  ((contMDiff_const.mul (ht.comp_contMDiff P.s_smooth)).div₀ (P.d_smooth.pow 4)
    (fun x => pow_ne_zero _ (P.d_pos x).ne')).sub
  ((contMDiff_const.mul (ht'.comp_contMDiff P.s_smooth)).div₀ (P.d_smooth.pow 3)
    (fun x => pow_ne_zero _ (P.d_pos x).ne'))

lemma first_compact (h : Banded T) : HasCompactSupport (P.first T) := by
  apply P.region.support h
  intro x hx
  change T (P.L x ^ 2) = 0 at hx
  simp [first,alpha,hx]

lemma second_compact (h : Banded T) (h₁ : Banded T') : HasCompactSupport (P.second T T') := by
  have hk : Banded (fun s => T s ^ 2 + T' s ^ 2) :=
    h.combine h₁ fun _ ht ht' => by simp [ht, ht']
  apply P.region.support hk
  intro x hx
  change T (P.L x ^ 2) ^ 2 + T' (P.L x ^ 2) ^ 2 = 0 at hx
  have hz : T (P.L x ^ 2) = 0 := by nlinarith [sq_nonneg (T' (P.L x ^ 2))]
  have hz' : T' (P.L x ^ 2) = 0 := by nlinarith [sq_nonneg (T (P.L x ^ 2))]
  simp [second,beta,hz,hz']

lemma green_first (h : ∀ s, HasDerivAt T (T' s) s) (x : M) :
    P.h.scalarGreenIntegrand P.E (P.first T) x =
      alphaD T T' (P.L x) * P.A x + alpha T (P.L x) * (P.Q x + P.A x / P.L x) := by
  unfold scalarGreenIntegrand first
  rw [P.test_deriv (alpha_deriv (P.positive x) (P.d_pos x) h), P.L_energy, P.bochner]
  rfl

lemma green_second (h : ∀ s, HasDerivAt T (T' s) s) (h' : ∀ s, HasDerivAt T' (T'' s) s)
    (hc : ContDiff ℝ ∞ T'') (x : M) :
    P.h.scalarGreenIntegrand P.L (P.second T T') x =
      betaD T T'' (P.L x) * (2 * P.E x) * P.E x + beta T T' (P.L x) * P.A x := by
  have ht' := smooth_of_derivative h' hc
  have hb := P.beta_reg (smooth_of_derivative h ht') ht'
  unfold scalarGreenIntegrand second
  rw [P.harmonic, mul_zero,add_zero,mvfderiv_fun_mul
    ((hb x).mdifferentiableAt (by simp)) ((P.E_smooth x).mdifferentiableAt (by simp))]
  open ContinuousLinearMap in
    simp only [add_apply, smul_apply,smul_eq_mul]
  rw [P.test_deriv (beta_deriv (l := P.L x) (P.d_pos x) h h'), P.L_self, P.E_deriv]
  unfold A V W
  dsimp only [Function.comp_apply]
  ring

end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
