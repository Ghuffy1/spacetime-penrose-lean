module
public import JSPPenrose.ScreenedRealEquation
public import FourierValueEstimate

@[expose] public section
noncomputable section
namespace JSPPenrose.ScreenedLaplacian
open MeasureTheory Filter TemperedDistribution TopologicalSpace
open EllipticPdes.Embedding
open scoped SchwartzMap Laplacian

/-- Weak jets of one real continuous solution, with a universal value bound.
The weak matrix is in fixed Euclidean coordinates and can depend measurably on x. -/
theorem exists_uniform_real_continuous_matrix_correction :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Fin 3 → Fin 3 → Spatial → ℝ)
      (_ : ∀ i j, AEStronglyMeasurable (A i j) volume) (b : ℝ) (_ : 0 ≤ b) (_ : b<1)
      (_ : ∀ᵐ x ∂volume, (∑ p : Fin 3 × Fin 3, |A p.1 p.2 x - (if p.1=p.2 then 1 else 0)|^2) ≤ b^2)
      (R : Lp ℝ 2 (volume : Measure Spatial)),
      ∃ (f : Spatial → ℝ) (first : Fin 3 → EnergySpace) (H : Fin 3 → Fin 3 → EnergySpace),
        Continuous f ∧ (∀ x, |f x| ≤ C * (‖R‖/(1-b))) ∧
        (∀ i, ‖first i‖ ≤ 2*Real.pi * (‖R‖/(1-b))) ∧
        EllipticPdes.HasWeakFDerivOn (⊤ : Opens Spatial) f (gradCLM (fun i x => (first i x).re)) volume ∧
        (∀ i, EllipticPdes.HasWeakFDerivOn (⊤ : Opens Spatial) (fun x => (first i x).re)
          (gradCLM (fun j x => (H j i x).re)) volume) ∧
        (∑ i, ∑ j, ∫ x, |((2*Real.pi)^2 : ℝ)⁻¹ * (H i j x).re|^2) ≤ (‖R‖/(1-b))^2 ∧
        (∀ᵐ x ∂volume, f x - ((2*Real.pi)^2 : ℝ)⁻¹ * (∑ i, ∑ j, A i j x * (H i j x).re) = R x) := by
  obtain ⟨C,hC,hval⟩ := screened_value_sup_bound
  refine ⟨C,hC,?_⟩
  intro A hm b hb hb1 hA R
  obtain ⟨g,v,first,H,hg,_,hv,h1,hf,h2,hen,he⟩ := exists_real_screened_equation A hm b hb hb1 hA R
  have hB : besselPotential Spatial ℂ 2 (v : 𝓢'(Spatial, ℂ)) = (g : 𝓢'(Spatial, ℂ)) := by
    rw [hv,besselPotential_besselPotential_apply]
    norm_num
  rw [bessel_potential_two_eq,smul_neg,← sub_eq_add_neg] at hB
  obtain ⟨F,hF,hn,hae,_⟩ := hval v g hB
  have hr : (fun x => (v x).re) =ᵐ[volume] (fun x => (F x).re) :=
    hae.mono (fun x hx => congrArg Complex.re hx)
  refine ⟨fun x => (F x).re,first,H,Complex.continuous_re.comp hF,?_,h1,?_,h2,hen,?_⟩
  · intro x
    exact (Complex.abs_re_le_norm _).trans ((hn x).trans (mul_le_mul_of_nonneg_left hg hC))
  · exact hf.congr_ae (by simpa using hr) Filter.EventuallyEq.rfl
  · filter_upwards [hr,he] with x hr he
    exact hr ▸ he

end JSPPenrose.ScreenedLaplacian
#print axioms JSPPenrose.ScreenedLaplacian.exists_uniform_real_continuous_matrix_correction
