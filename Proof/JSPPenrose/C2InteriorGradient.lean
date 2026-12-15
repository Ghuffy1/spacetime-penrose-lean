module
public import JSPPenrose.C2InteriorHessian
public import JSPPenrose.C2MorreyBound
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open MeasureTheory Filter Set Finset EllipticPdes.Regularity EllipticPdes.Sobolev Metric
open scoped ENNReal NNReal ContDiff Topology

theorem principal_memLp_of_coefficients_c2 (A : E → Mat) (S : Set E) (hS : IsCompact S)
    (w : E → ℝ) (hw : ContDiff ℝ 2 w) (hs : tsupport w ⊆ S)
    (hA : ∀ i j, ContinuousOn (fun x => A x i j) S) :
    MemLp (classicalPrincipal A w) 4 volume := by
  let f := classicalPrincipal A w
  have hcont : ContinuousOn f S := by
    change ContinuousOn (fun x => ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ w) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    apply (hA i j).mul
    exact ((((hw.fderiv_right (m:=1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const).continuousOn
  have hout (x) (hx : x ∉ S) : f x=0 := by
    have h0 : w =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hs ht))
    have hder := (h0.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
    simp [f,classicalPrincipal,hder,fderiv_zero]
  classical
  have heq : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx f
    · exact (indicator_of_notMem hx f).trans (hout x hx).symm
  have hs' := hS.measurableSet
  rw [show classicalPrincipal A w = S.indicator f from heq.symm]
  apply (memLp_indicator_iff_restrict hs'.nullMeasurableSet).mpr
  obtain ⟨d,hd⟩ := hS.exists_bound_of_continuousOn hcont
  letI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_ne_top
  exact MemLp.of_bound (hcont.aestronglyMeasurable hs') d ((ae_restrict_mem hs').mono hd)

theorem interior_quadratic_gradient_c2 (ell K Λ : ℝ) (hell : 0 < ell) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) :
    ∃ δ > (0:ℝ), ∃ m > (0:ℝ), ∀ L D V J : ℝ, 0 ≤ L → 0 ≤ D → 0 ≤ V → 0 ≤ J → ∃ T ≥ (0:ℝ),
      ∀ (A₀ : Mat) (A : E → Mat) (u η base : E → ℝ) (c : ℝ),
      (∀ ξ : E, ell * ‖ξ‖^2 ≤ A₀.toQuadraticForm' ξ) →
      ContDiff ℝ 2 u → ContDiff ℝ (⊤:ℕ∞) η → HasCompactSupport η →
      volume.real (tsupport η) ≤ V → (∀ j : Fin 3, (∫ x, partialD j η x^8) ≤ D) →
      (∀ᵐ x ∂volume, x ∈ tsupport η → ∀ i j, |A x i j-A₀ i j| ≤ δ*ell) →
      (∀ x ∈ tsupport η, |η x| ≤ 1 ∧ |u x-c| ≤ m ∧
        (∀ i, |partialD i η x| ≤ L) ∧ (∀ i j, |partialD i (partialD j η) x| ≤ L)) →
      (∀ x ∈ tsupport η, ∀ i j, |A x i j| ≤ Λ) →
      IntegrableOn (fun x => (base x)^4) (tsupport η) → (∫ x in tsupport η, (base x)^4) ≤ J →
      (∀ x ∈ tsupport η, 0 ≤ base x) →
      (∀ x ∈ tsupport η, |classicalPrincipal A u x| ≤ base x + K*(∑ i : Fin 3, (partialD i u x)^2)) →
      (∀ i j, ContinuousOn (fun x => A x i j) (tsupport η)) →
      ∀ x, η =ᶠ[nhds x] (fun _ => (1:ℝ)) → ∀ j : Fin 3, |partialD j u x| ≤ T := by
  obtain ⟨δ,hδ,m,hm,hinner⟩ := interior_quadratic_hessian_c2 ell K Λ hell hK hΛ
  refine ⟨δ,hδ,m,hm,?_⟩
  intro L D V J hL hD hV hJ
  obtain ⟨T,hT,hest⟩ := hinner L D V J hL hD hV hJ
  obtain ⟨C,hC⟩ := pointwise_partial_from_energy_c2
  refine ⟨4*m+(C:ℝ)*(1+T),by positivity,?_⟩
  intro A₀ A u η base c hco hu hη hc hvol hcost hosc hb hA hbi hJb hbpos hsrc hAc x hlocal j
  let v := fun x => u x-c
  let w := cutProfile η v
  have hw : ContDiff ℝ 2 w := ((hη.of_le (by simp)).mul (hη.of_le (by simp))).mul (hu.sub contDiff_const)
  have hwc : HasCompactSupport w := (hc.mul_right (f':=η)).mul_right
  have hs : tsupport w ⊆ tsupport η := tsupport_mul_subset_left.trans tsupport_mul_subset_left
  have hH := hest A₀ A u η base c hco hu hη hc hvol hcost hosc hb hA hbi hJb hbpos hsrc
    (principal_memLp_of_coefficients_c2 A _ hc w hw hs hAc)
  have hglobal (y) : |w y| ≤ m := by
    by_cases hy : y ∈ tsupport η
    · obtain ⟨h1,h2,_,_⟩ := hb y hy
      change |η y * η y * (u y-c)| ≤ m
      simp only [abs_mul]
      calc
        _ ≤ (1:ℝ)*1*m := by gcongr
        _ = m := by ring
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hy (hs ht)),abs_zero]
      exact hm.le
  have hgrad := hC w hw hwc m T hm.le hT hglobal hH
  have heq : w =ᶠ[nhds x] v := by
    filter_upwards [hlocal] with y hy
    simp [w,cutProfile,hy]
  have heq' : partialD j w x = partialD j u x := by
    change fderiv ℝ w x _ = fderiv ℝ u x _
    rw [heq.fderiv_eq]
    simp only [v,fderiv_sub_const]
  exact heq' ▸ (hgrad j x)

end JSPPenrose.LocalLpFreezing
