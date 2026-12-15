module
public import JSPPenrose.DirichletForcedCutoff
public import JSPPenrose.DirichletFourthEnergy

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open MeasureTheory Filter Set Finset EllipticPdes.Regularity EllipticPdes.Sobolev
open scoped ENNReal ContDiff

/-- The square of the cutoff places the same weight on the natural quadratic source
and on the gradient in the interpolation inequality. The small amplitude threshold
depends only on ellipticity, the coefficient bound and the quadratic growth coefficient.
All cutoff derivative and volume costs enter only the final bound. -/
theorem dirichlet_quadratic_hessian_c2 (ell K Λ : ℝ) (hell : 0 < ell) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) :
    ∃ δ > (0:ℝ), ∃ m > (0:ℝ), ∀ L D V J : ℝ, 0 ≤ L → 0 ≤ D → 0 ≤ V → 0 ≤ J → ∃ T ≥ (0:ℝ),
      ∀ (A₀ : Mat) (A : E → Mat) (u η base : E → ℝ) (c : ℝ),
      (∀ ξ : E, ell * ‖ξ‖^2 ≤ A₀.toQuadraticForm' ξ) →
      ContDiff ℝ 2 u → ContDiff ℝ (⊤:ℕ∞) η → HasCompactSupport η →
      posVolume.real (tsupport η) ≤ V → (∀ j : Fin 3, (∫ x, partialD j η x^8 ∂posVolume) ≤ D) →
      (∀ x ∈ posSide, x ∈ tsupport η → ‖Elliptic.matrixCLM (A x)-Elliptic.matrixCLM A₀‖ ≤ δ*ell) →
      (∀ x : E, x 0=0 → u x=c) →
      (∀ x ∈ tsupport η, x∈posSide → |η x| ≤ 1 ∧ |u x-c| ≤ m ∧
        (∀ i, |partialD i η x| ≤ L) ∧ (∀ i j, |partialD i (partialD j η) x| ≤ L)) →
      (∀ x ∈ tsupport η, x∈posSide → ∀ i j, |A x i j| ≤ Λ) →
      IntegrableOn (fun x => (base x)^4) (tsupport η) posVolume → (∫ x in tsupport η, (base x)^4 ∂posVolume) ≤ J →
      (∀ x ∈ tsupport η, x∈posSide → 0 ≤ base x) →
      (∀ x ∈ tsupport η, x∈posSide → |classicalPrincipal A u x| ≤ base x + K*(∑ i : Fin 3, (partialD i u x)^2)) →
      MemLp (classicalPrincipal A (cutProfile η (fun x => u x-c))) 4 posVolume →
      (∫ x, ‖iteratedFDeriv ℝ 2 (cutProfile η (fun y => u y-c)) x‖^(4:ℕ) ∂posVolume) ≤ T := by
  obtain ⟨C,δ,hδ,hfreeze⟩ := dirichlet_fourth_energy
  let q := 64*((C:ℝ)/ell)^4
  let k := K+18*Λ
  let θ : ℝ := 64*(14*28^3)
  let N := θ*(3*q*k^4+16)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hθ : 0 ≤ θ := by norm_num [θ]
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let m := min 1 (1/(2*(N+1)))
  have hm : 0 < m := lt_min one_pos (by positivity)
  have hpow : m^4 ≤ m := by
    simpa only [pow_one] using pow_le_pow_of_le_one hm.le (min_le_left _ _) (show 1 ≤ 4 by decide)
  have hsmall : N*m^4 ≤ 1/2 := by
    have hh : m*(2*(N+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [hh,hm.le,mul_le_mul_of_nonneg_left hpow hN]
  refine ⟨δ,hδ,m,hm,?_⟩
  intro L D V J hL hD hV hJ
  let e := cutError L m
  let b := 9*Λ*e
  let a := (16*32^7)*m^8*D
  let S₀ := 3*a+θ*m^4*(3*q*((8*(J+V*b^4)))+3*(V*e^4))
  have he0 : 0 ≤ e := by dsimp only [e,cutError]; positivity
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have hS₀ : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  refine ⟨q*((8*(J+V*b^4))+k^4*(2*S₀)),by positivity,?_⟩
  intro A₀ A u η base c hco hu hη hc hvol hcost hosc hzero hb hA hbi hJb hbpos hsrc hf
  let v := fun x => u x-c
  let w := cutProfile η v
  let H := ∫ x, ‖iteratedFDeriv ℝ 2 w x‖^(4:ℕ) ∂posVolume
  let G (j : Fin 3) := ∫ x, (cutPartial η v j x)^8 ∂posVolume
  let S := G 0 + G 1 + G 2
  have hS : 0 ≤ S := by dsimp only [S,G]; positivity
  have hv : ContDiff ℝ 2 v := hu.sub contDiff_const
  have hw : ContDiff ℝ 2 w := ((hη.of_le (by simp)).mul (hη.of_le (by simp))).mul hv
  have hsupp : tsupport w ⊆ tsupport η :=
    tsupport_mul_subset_left.trans tsupport_mul_subset_left
  have hpd (j : Fin 3) : partialD j v = partialD j u := by funext y; simp only [v,partialD,fderiv_sub_const]
  have hpr (x : E) : classicalPrincipal A v x = classicalPrincipal A u x := by
    rw [classicalPrincipal_eq_partial A (hv.of_le (by simp) |>.contDiffAt),
      classicalPrincipal_eq_partial A (hu.of_le (by simp) |>.contDiffAt)]
    simp only [hpd]
  have hsource (x) (hx : x ∈ tsupport η) (hp : x∈posSide) : |classicalPrincipal A v x| ≤ base x + K*(∑ i : Fin 3, (partialD i v x)^2) := by
    simp only [hpr,hpd]
    exact hsrc x hx hp
  have hwc : HasCompactSupport w := (hc.mul_right (f':=η)).mul_right
  have hvz (x : E) (hx : x 0=0) : v x=0 := by simp [v,hzero x hx]
  have hwz (x : E) (hx : x 0=0) : w x=0 := by simp [w,cutProfile,hvz x hx]
  have hF := hfreeze A₀ ell hell hco A (tsupport η) w hc hw hsupp hwz hosc hf
  have hPF := dirichlet_principal_fourth hη hv hc hL hm.le hΛ hK hb hA base hbi hbpos hsource hf
  have hQ : H ≤ q*((8*(J+V*b^4))+k^4*S) := by
    apply hF.trans
    apply (mul_le_mul_of_nonneg_left hPF (by positivity)).trans
    simp only [Fin.sum_univ_three]
    change ((C:ℝ)/ell)^4*(64*(8*((∫ x in tsupport η, (base x)^4 ∂posVolume)+posVolume.real (tsupport η)*b^4)+k^4*S)) ≤ q*((8*(J+V*b^4))+k^4*S)
    have hVb := mul_le_mul_of_nonneg_right hvol (pow_nonneg hb0 4)
    dsimp only [q]
    nlinarith only [mul_le_mul_of_nonneg_left hVb (by positivity : 0 ≤ 64*((C:ℝ)/ell)^4),
      mul_le_mul_of_nonneg_left hJb (by positivity : 0 ≤ 64*((C:ℝ)/ell)^4)]
  have hG (j : Fin 3) : G j ≤ a + θ*m^4*(H+V*e^4+16*G j) := by
    have hi := dirichlet_weighted_interpolation j v η hv (hη.of_le (by simp)) hc hvz m
      (fun x hx hxp => (hb x hx hxp).2.1)
    have hd := dirichlet_diagonal_fourth hη hv hc hL hm.le hb j
    have hdi := hd.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hvol (pow_nonneg he0 4))) le_rfl)
      (by norm_num : (0:ℝ) ≤ 64))
    apply hi.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (hcost j) (by positivity))
      (mul_le_mul_of_nonneg_left hdi (by positivity))).trans_eq
    dsimp only [a,θ,H,w,e,G,cutPartial]
    ring
  have hsum := add_le_add (add_le_add (hG 0) (hG 1)) (hG 2)
  change S ≤ _ at hsum
  have hscaled := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ θ*m^4*3)
  have hAbs := mul_le_mul_of_nonneg_right hsmall hS
  have hSle : S ≤ 2*S₀ := by
    dsimp only [N] at hAbs
    dsimp only [S₀]
    change G 0 + G 1 + G 2 ≤ _ at hsum
    dsimp only [S] at hscaled hAbs ⊢
    linarith only [hsum,hscaled,hAbs]
  apply hQ.trans
  gcongr

end JSPPenrose.LocalLpFreezing
