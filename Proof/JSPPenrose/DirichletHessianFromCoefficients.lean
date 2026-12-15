module
public import JSPPenrose.DirichletQuadraticHessian
public import JSPPenrose.DirichletFourthEnergy

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open MeasureTheory Filter Set Finset EllipticPdes.Regularity EllipticPdes.Sobolev
open scoped ENNReal ContDiff

theorem principal_memLp_on_positive_side (A : E → Mat) (S : Set E) (hS : IsCompact S)
    (w : E → ℝ) (hw : ContDiff ℝ 2 w) (hs : tsupport w ⊆ S)
    (Λ : ℝ) (hΛ : 0≤Λ) (hA : ∀ x∈S, x∈posSide → ∀ i j, |A x i j|≤Λ)
    (hAc : ∀ i j, ContinuousOn (fun y => A y i j) (S∩posSide)) :
    MemLp (classicalPrincipal A w) 4 posVolume := by
  let f := classicalPrincipal A w
  have hsmeas := hS.measurableSet.inter measurable_posSide
  have hcont : ContinuousOn f (S∩posSide) := by
    change ContinuousOn (fun x => ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ w) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) _
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (hAc i j).mul (((((hw.fderiv_right (m:=1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const).continuousOn)
  have hout (x) (hx : x∉S) : f x=0 := by
    have heq : w =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hs ht))
    have hh := (heq.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
    simp [f,classicalPrincipal,hh,fderiv_zero]
  let g := (S∩posSide).indicator f
  have hm : AEStronglyMeasurable g volume := (aestronglyMeasurable_indicator_iff hsmeas).mpr
    (hcont.aestronglyMeasurable hsmeas)
  have hwc : HasCompactSupport w := hS.of_isClosed_subset (isClosed_tsupport _) hs
  have hvm : MemLp (iteratedFDeriv ℝ 2 w) 4 volume :=
    (hw.continuous_iteratedFDeriv (by norm_num)).memLp_of_hasCompactSupport (hwc.iteratedFDeriv 2)
  have hdom (x : E) : ‖g x‖ ≤ (9*Λ)*‖iteratedFDeriv ℝ 2 w x‖ := by
    by_cases hx : x∈S∩posSide
    · rw [show g x=f x from indicator_of_mem hx f,Real.norm_eq_abs]
      rw [show f x= _ from classicalPrincipal_eq_partial A hw.contDiffAt]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, Λ*‖iteratedFDeriv ℝ 2 w x‖ := by
          apply Finset.sum_le_sum
          intro i _
          apply (Finset.abs_sum_le_sum_abs ..).trans
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (hA x hx.1 hx.2 i j) (partial_second_abs_le hw i j x) (abs_nonneg _) hΛ
        _ = _ := by simp; ring
    · rw [show g x=0 from indicator_of_notMem hx f,norm_zero]
      positivity
  have hgm : MemLp g 4 volume := (hvm.norm.const_mul (9*Λ)).mono' hm (ae_of_all _ hdom)
  have heq : g =ᵐ[posVolume] f := by
    filter_upwards [ae_restrict_mem measurable_posSide] with y hy
    by_cases h : y∈S
    · exact indicator_of_mem (show y∈S∩posSide from ⟨h,hy⟩) _
    · exact (indicator_of_notMem (show y∉S∩posSide from fun h' => h h'.1) _).trans (hout y h).symm
  exact (memLp_congr_ae heq).mp (hgm.mono_measure Measure.restrict_le_self)

theorem dirichlet_quadratic_hessian_from_coefficients (ell K Λ : ℝ) (hell : 0 < ell) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) :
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
      (∀ i j, ContinuousOn (fun x => A x i j) (tsupport η ∩ posSide)) →
      (∫ x, ‖iteratedFDeriv ℝ 2 (cutProfile η (fun y => u y-c)) x‖^(4:ℕ) ∂posVolume) ≤ T := by
  obtain ⟨δ,hδ,m,hm,hq⟩ := dirichlet_quadratic_hessian_c2 ell K Λ hell hK hΛ
  refine ⟨δ,hδ,m,hm,?_⟩
  intro L D V J hL hD hV hJ
  obtain ⟨T,hT,hest⟩ := hq L D V J hL hD hV hJ
  refine ⟨T,hT,?_⟩
  intro A₀ A u η base c hco hu hη hc hvol hcost hosc hzero hb hA hbi hJb hbpos hsrc hAc
  apply hest A₀ A u η base c hco hu hη hc hvol hcost hosc hzero hb hA hbi hJb hbpos hsrc
  exact principal_memLp_on_positive_side A _ hc _ (((hη.of_le (by simp)).mul (hη.of_le (by simp))).mul (hu.sub contDiff_const))
    (tsupport_mul_subset_left.trans tsupport_mul_subset_left) Λ hΛ hA hAc

end JSPPenrose.LocalLpFreezing
