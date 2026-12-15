module
public import JSPPenrose.TauVariableCoefficient
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Calculus.Morse.Linearization
public import CutoffGN
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open TauCeti Filter MeasureTheory TopologicalSpace Set
open scoped Distributions InnerProductSpace ENNReal NNReal
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def classicalPrincipal (A : E → Mat) (u : E → ℝ) (x : E) : ℝ :=
  ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The Hessian estimate for an actual smooth compactly supported cutoff field
in a chart whose principal matrix is close to a fixed coercive matrix. -/
theorem smooth_local_freezing :
    ∃ C : ℝ≥0, ∃ δ > (0:ℝ), ∀ (A₀ : Mat) (ell : ℝ), 0 < ell →
      (∀ ξ : E, ell * ‖ξ‖^2 ≤ A₀.toQuadraticForm' ξ) →
      ∀ (A : E → Mat) (s : Set E) (φ : E → ℝ),
        IsClosed s → ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ s →
        (∀ᵐ x ∂volume, x ∈ s → ∀ i j, |A x i j - A₀ i j| ≤ δ*ell) →
        MemLp (classicalPrincipal A φ) 4 volume →
        lpNorm (iteratedFDeriv ℝ 2 φ) 4 volume ≤ C/ell * lpNorm (classicalPrincipal A φ) 4 volume := by
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C,δ,hδ,hCZ⟩ := PDE.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq_of_abs_sub_le
    (n:=3) (p:=4) (by norm_num) (by norm_num)
  refine ⟨C,δ,hδ,?_⟩
  intro A₀ ell hell hA₀ A s φ hs hφ hcompact hsub hosc hf
  let test : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ, hcompact, subset_univ _⟩
  let u := Wkp.ofTestFunctionₗ (mu:=volume) (p:=4) 2 test
  let μ := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hμ : μ = volume := by simp [μ]
  have hf' : MemLp (classicalPrincipal A φ) 4 μ := hμ ▸ hf
  let f := hf'.toLp (classicalPrincipal A φ)
  have hval : Wkp.value 2 u =ᵐ[μ] φ := by
    rw [show Wkp.value 2 u = testFunctionLp 4 test from Wkp.value_ofTestFunctionₗ 2 test]
    exact testFunctionLp_apply_ae 4 test
  have hoff : ∀ᵐ x ∂volume, x ∉ s → Wkp.value 2 u x = 0 := by
    have hval' := hval
    rw [hμ] at hval'
    filter_upwards [hval'] with x hx hxs
    exact hx.trans (image_eq_zero_of_notMem_tsupport (fun ht => hxs (hsub ht)))
  have hstrong : ∀ᵐ x ∂volume, ∑ i, ∑ j, A x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x := by
    have hH' := iteratedGradientTestFunctionLp_apply_ae (mu:=volume) 4 1 test
    simp only [Opens.coe_top, Measure.restrict_univ] at hH'
    have hfval : f =ᵐ[volume] classicalPrincipal A φ := by
      simpa only [μ, Opens.coe_top, Measure.restrict_univ] using hf'.coeFn_toLp
    filter_upwards [hH', hfval] with x hH hfx
    rw [show Wkp.iteratedGradient 1 u = _ from Wkp.iteratedGradient_ofTestFunctionₗ 1 test, hH, hfx]
    dsimp only [classicalPrincipal]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedGradientTestFunction_def,iteratedGradientChain_succ,iteratedGradientChain_zero,
      fderiv_gradient, inner_hessianOperator_left]
    rfl
  have hc := hCZ hell hA₀ hs le_rfl hosc u f hoff hstrong
  rw [Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 1 _ (hφ.of_le (by simp) : ContDiff ℝ 2 φ).contDiffOn
    hval] at hc
  have hfNorm : ‖f‖ = lpNorm (classicalPrincipal A φ) 4 volume := by
    change ‖hf'.toLp (classicalPrincipal A φ)‖ = _
    rw [Lp.norm_toLp]
    change (eLpNorm (classicalPrincipal A φ) 4 μ).toReal = _
    rw [hμ, lpNorm]
  rw [hfNorm] at hc
  simpa only [Opens.coe_top, Measure.restrict_univ] using hc

end JSPPenrose.LocalLpFreezing
