module
public import JSPPenrose.LocalLpEstimate
public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Basic
public import TauCeti.Analysis.Sobolev.Trace.Kernel
import all TauCeti.Analysis.Sobolev.Trace.IntegrationByParts

@[expose] public section
noncomputable section
namespace JSPPenrose.CompactFlatHessian
open Set Filter MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped Topology ENNReal NNReal RealInnerProductSpace Distributions ContDiff
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
local notation "V" => WithLp 2 (ℝ × E)

/-- A compactly supported C¹ representative with classical zero boundary values has
zero Sobolev trace. The integration-by-parts boundary term is evaluated on the
actual field. -/
theorem classical_mem_w1p0_halfspace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : ℝ)
    (w : W1p (volume : Measure V) (normalHalfSpace (E:=E) a) p) (v : V → ℝ)
    (hv : ContDiff ℝ 1 v) (hw : W1p.value w =ᵐ[volume.restrict (normalHalfSpace (E:=E) a)] v)
    (hz : ∀ y : E, v (WithLp.toLp 2 (a,y))=0) :
    w ∈ w1p0Submodule volume (normalHalfSpace (E:=E) a) p := by
  apply (W1p.mem_w1p0Submodule_normalHalfSpace_iff hp a w).mpr
  apply (TauCeti.extendByZeroₗᵢ_mem_w1pSubmodule_iff_boundary_eq_zero a w (0 : Lp ℝ p volume) ?_).mpr rfl
  intro φ e
  have hφ : ContDiff ℝ 1 (φ : V → ℝ) := φ.contDiff.of_le (by simp)
  have hd := setIntegral_normalHalfSpace_fderiv_apply (hφ.mul hv) (φ.hasCompactSupport.mul_right) a e
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn w hv.contDiffOn hw
  have heq : (fun x => fderiv ℝ (φ : V → ℝ) x e * W1p.value w x + φ x * inner ℝ e (W1p.gradient w x))
      =ᵐ[volume.restrict (normalHalfSpace (E:=E) a)] (fun x => fderiv ℝ (fun t => φ t*v t) x e) := by
    filter_upwards [hw,hgrad] with x hx hg
    rw [hx,hg,fderiv_fun_mul (hφ.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x),
      real_inner_comm,inner_gradient_left]
    simp [add_comm,mul_comm]
  rw [integral_congr_ae heq,hd]
  simp [hz]

/-- The half-space small-oscillation estimate for an actual C² extension whose
boundary restriction vanishes. The resulting bound is solely on its positive side. -/
theorem compact_c2_halfspace_lp {p : ℝ≥0∞} [Fact (1≤p)] (hp : 1<p) (hp' : p≠⊤) :
    ∃ C : ℝ≥0, ∃ δ > (0:ℝ), ∀ (a : ℝ) (A₀ : V →L[ℝ] V) (ell : ℝ), 0 < ell →
      (∀ v : V, ell*‖v‖^2 ≤ inner ℝ (A₀ v) v) →
      ∀ (A : V → V →L[ℝ] V) (K : Set V) (u : V → ℝ), IsCompact K →
      ContDiff ℝ 2 u → tsupport u ⊆ K → (∀ y : E, u (WithLp.toLp 2 (a,y))=0) →
      let μ := (volume : Measure V).restrict (normalHalfSpace (E:=E) a)
      let s := fun x => traceCLM ℝ V (A x ∘L hessianOperator u x)
      (∀ᵐ x ∂μ, x ∈ K → ‖A x-A₀‖ ≤ δ*ell) → MemLp s p μ →
      lpNorm (iteratedFDeriv ℝ 2 u) p μ ≤ ((C:ℝ)/ell)*lpNorm s p μ := by
  obtain ⟨C,δ,hδ,hCZ⟩ := TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace (E:=E) hp hp'
  refine ⟨C,δ,hδ,?_⟩
  intro a A₀ ell hell hc A K u hK hu hsupp hz μ s hnear hmem
  have huc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hm (i : ℕ) (hi : i ≤ 2) : MemLp (iteratedFDeriv ℝ i u) p μ := by
    have h : MemLp (iteratedFDeriv ℝ i u) p volume :=
      (hu.continuous_iteratedFDeriv (by exact_mod_cast hi)).memLp_of_hasCompactSupport (huc.iteratedFDeriv i)
    exact h.mono_measure Measure.restrict_le_self
  obtain ⟨w,hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu:=volume) (Omega:=normalHalfSpace (E:=E) a) (p:=p) 2 hu.contDiffOn hm
  have hgrad := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w hu.contDiffOn hw
  have hnorm := Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 1 w hu.contDiffOn hw
  have htrace : Wkp.firstOrder 1 w ∈ w1p0Submodule volume (normalHalfSpace (E:=E) a) p :=
    classical_mem_w1p0_halfspace hp' a _ u (hu.of_le (by norm_num)) (by simpa only [Wkp.value_firstOrder] using hw) hz
  let F := hmem.toLp s
  have heq : ∀ᵐ x ∂μ, traceCLM ℝ V (A x ∘L Wkp.iteratedGradient 1 w x) = F x := by
    filter_upwards [hgrad,hmem.coeFn_toLp] with x hx hfx
    rw [hfx,hx,iteratedGradientChain_succ,iteratedGradientChain_zero,fderiv_gradient]
  have hb := hCZ a hell hc (s:=K) (A:=A) hK.isClosed le_rfl hnear w F htrace
    (hw.mono fun x hx hxK => hx.trans (image_eq_zero_of_notMem_tsupport fun h => hxK (hsupp h))) heq
  have hn : ‖F‖ = lpNorm s p μ := by
    rw [Lp.norm_def]
    change (eLpNorm (⇑F) p μ).toReal=_
    rw [eLpNorm_congr_ae hmem.coeFn_toLp]
    rfl
  rwa [hnorm,hn] at hb

end JSPPenrose.CompactFlatHessian
