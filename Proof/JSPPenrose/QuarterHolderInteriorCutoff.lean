module
public import JSPPenrose.HessianMorreyClosedHalf
public import JSPPenrose.C2InteriorGradient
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

theorem interior_quadratic_gradient_quarter_c2 (ell K Λ : ℝ) (hell : 0 < ell) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) :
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
      ∀ x, η =ᶠ[nhds x] (fun _ => (1:ℝ)) → ∀ y, η =ᶠ[nhds y] (fun _ => (1:ℝ)) → dist x y≤1 →
        dist (fderiv ℝ u x) (fderiv ℝ u y)≤T*dist x y^(1/4:ℝ) := by
  obtain ⟨δ,hδ,m,hm,hinner⟩ := interior_quadratic_hessian_c2 ell K Λ hell hK hΛ
  refine ⟨δ,hδ,m,hm,?_⟩
  intro L D V J hL hD hV hJ
  obtain ⟨T,hT,hest⟩ := hinner L D V J hL hD hV hJ
  obtain ⟨C,hC,hh⟩ := JSPPenrose.FixedProfileJet.whole_gradient_quarter_of_hessian_four
  refine ⟨C*(1+T),by positivity,?_⟩
  intro A₀ A u η base c hco hu hη hc hvol hcost hosc hb hA hbi hJb hbpos hsrc hAc x hx y hy hxy
  let v := fun x => u x-c
  let w := cutProfile η v
  have hw : ContDiff ℝ 2 w := ((hη.of_le (by simp)).mul (hη.of_le (by simp))).mul (hu.sub contDiff_const)
  have hwc : HasCompactSupport w := (hc.mul_right (f':=η)).mul_right
  have hs : tsupport w ⊆ tsupport η := tsupport_mul_subset_left.trans tsupport_mul_subset_left
  have hH := hest A₀ A u η base c hco hu hη hc hvol hcost hosc hb hA hbi hJb hbpos hsrc
    (principal_memLp_of_coefficients_c2 A _ hc w hw hs hAc)
  have hit (a : E) (ha : η =ᶠ[nhds a] (fun _ => (1:ℝ))) : fderiv ℝ w a = fderiv ℝ u a := by
    have he : w =ᶠ[nhds a] v := by filter_upwards [ha] with t ht; simp [w,cutProfile,ht]
    simp only [he.fderiv_eq,v,fderiv_sub_const]
  simpa only [hit x hx,hit y hy] using hh w hw hwc T hH x y hxy

end JSPPenrose.LocalLpFreezing
#print axioms JSPPenrose.LocalLpFreezing.interior_quadratic_gradient_quarter_c2
