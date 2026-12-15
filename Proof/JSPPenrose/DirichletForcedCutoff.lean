module
public import JSPPenrose.DirichletDiagonal
import all JSPPenrose.CompactQuadraticAbsorption
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open MeasureTheory Filter Set Finset CompactFlatHessian EllipticPdes.Regularity EllipticPdes.Sobolev
open scoped ENNReal ContDiff
theorem dirichlet_principal_fourth {A : E → Mat} {η u : E → ℝ} (hη : ContDiff ℝ (⊤:ℕ∞) η)
    (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport η) {L m Λ K : ℝ}
    (hL : 0 ≤ L) (hm : 0 ≤ m) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (hb : ∀ x ∈ tsupport η, x∈posSide → |η x| ≤ 1 ∧ |u x| ≤ m ∧
      (∀ i, |partialD i η x| ≤ L) ∧ (∀ i j, |partialD i (partialD j η) x| ≤ L))
    (hA : ∀ x ∈ tsupport η, x∈posSide → ∀ i j, |A x i j| ≤ Λ)
    (base : E → ℝ) (hbi : IntegrableOn (fun x => (base x)^4) (tsupport η) posVolume)
    (hbpos : ∀ x ∈ tsupport η, x∈posSide → 0 ≤ base x)
    (hs : ∀ x ∈ tsupport η, x∈posSide → |classicalPrincipal A u x| ≤ base x + K*(∑ i : Fin 3, (partialD i u x)^2))
    (hf : MemLp (classicalPrincipal A (cutProfile η u)) 4 posVolume) :
    (∫ x, (classicalPrincipal A (cutProfile η u) x)^4 ∂posVolume) ≤
      64*(8*((∫ x in tsupport η, (base x)^4 ∂posVolume)+posVolume.real (tsupport η)*(9*Λ*cutError L m)^4) +
        (K+18*Λ)^4*(∑ i : Fin 3, ∫ x, (cutPartial η u i x)^8 ∂posVolume)) := by
  classical
  let S := tsupport η
  let b := 9*Λ*cutError L m
  let k := K+18*Λ
  let G (j : Fin 3) (x : E) := (cutPartial η u j x)^8
  have hb0 : 0 ≤ b := by dsimp only [b,cutError]; positivity
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hS : MeasurableSet S := (isClosed_tsupport η).measurableSet
  have hBase : Integrable (S.indicator (fun _ => b^4)) posVolume :=
    (integrableOn_const (hc.measure_ne_top (μ:=posVolume))).integrable_indicator hS
  have hSrc : Integrable (S.indicator (fun x => (base x)^4)) posVolume :=
    hbi.integrable_indicator hS
  have hG (i : Fin 3) := (cutoff_gradient_integrable_c2 η u hη.continuous hu hc i).integrableOn (s:=posSide)
  have hfi : Integrable (fun x => (classicalPrincipal A (cutProfile η u) x)^4) posVolume :=
    by simpa only [Real.norm_eq_abs,(by decide : Even 4).pow_abs] using hf.integrable_norm_pow (p:=4) (by norm_num)
  have hpoint (x : E) (hxp : x∈posSide) : (classicalPrincipal A (cutProfile η u) x)^4 ≤
      64*(8*(S.indicator (fun x => (base x)^4) x+S.indicator (fun _ => b^4) x)+k^4*(G 0 x + G 1 x + G 2 x)) := by
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
      obtain ⟨hηx,hux,hDx,hHx⟩ := hb x hx hxp
      have h := principal_cutoff_growth_source (hη.of_le (by simp) |>.contDiffAt) (hu.of_le (by simp) |>.contDiffAt)
        hηx hux hDx hHx (hA x hx hxp) hK (hbpos x hx hxp) (hs x hx hxp)
      have hsource : |classicalPrincipal A (cutProfile η u) x| ≤ (base x+b) +
          k*((cutPartial η u 0 x)^2+(cutPartial η u 1 x)^2+(cutPartial η u 2 x)^2) := by
        simpa only [cutSq,Fin.sum_univ_three] using h
      have hc4 := fourth_of_quadratic_source (add_nonneg (hbpos x hx hxp) hb0) hk hsource
      dsimp only [G]
      linarith only [hc4, fourth_add (base x) b]
    · have hz : cutProfile η u =ᶠ[nhds x] (0 : E → ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [cutProfile,hy]
      have hder := hz.fderiv (𝕜:=ℝ)
      have hess := hder.fderiv_eq (𝕜:=ℝ)
      have hzero : classicalPrincipal A (cutProfile η u) x = 0 := by
        simp [classicalPrincipal,hess,fderiv_zero]
      simp only [hzero,indicator_of_notMem hx,zero_pow (by decide : 4 ≠ 0)]
      dsimp only [G]
      positivity
  have h01 := (hG 0).add (hG 1)
  have h012 := h01.add (hG 2)
  have hsumBase := hSrc.add hBase
  have hi := integral_mono_ae hfi (((hsumBase.const_mul 8).add (h012.const_mul (k^4))).const_mul 64) ((ae_restrict_mem measurable_posSide).mono hpoint)
  rw [integral_const_mul] at hi
  have hab := integral_add hSrc hBase
  have ha := integral_add (hsumBase.const_mul 8) (h012.const_mul (k^4))
  have h2 := integral_add h01 (hG 2)
  have h1 := integral_add (hG 0) (hG 1)
  simp only [Pi.add_apply] at hi ha hab h2 h1
  rw [ha,integral_const_mul,integral_const_mul,hab,h2,h1,integral_indicator hS,integral_indicator hS,setIntegral_const,smul_eq_mul] at hi
  simpa only [Fin.sum_univ_three] using hi


end JSPPenrose.LocalLpFreezing
