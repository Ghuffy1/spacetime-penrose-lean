module

public import JSPPenrose.MorreyDirichletSolution
public import EllipticPdes.Sobolev.GraphLattice

/-! The actual upper truncation of the Morrey-source Dirichlet solution satisfies its energy inequality. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set EllipticPdes
open scoped Topology RealInnerProductSpace

theorem dirichlet_upper_truncation_energy
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : IsOpen region)
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict region))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ bound)
    (ellipticity : ℝ)
    (hcoercive : ∀ᵐ point ∂volume.restrict region,
      ∀ vector : EuclideanSpace ℝ (Fin dimension), ellipticity * ‖vector‖ ^ (2 : ℕ) ≤
        inner ℝ (coefficient point vector) vector)
    (measure : Measure (EuclideanSpace ℝ (Fin dimension)))
    (habsolutelyContinuous : measure ≪ volume.restrict region)
    (function : H1Graph.H01 volume region)
    (hequation : ∀ test : H1Graph.H01 volume region,
      (∫ point in region, inner ℝ (coefficient point (H1Graph.gradL function.val point))
        (H1Graph.gradL test.val point)) = ∫ point, H1Graph.fnL test.val point ∂measure)
    (level : ℝ) (hlevel : 0 ≤ level) :
    ∃ truncation : H1Graph.H01 volume region,
      H1Graph.fnL truncation.val =ᵐ[volume.restrict region]
        (fun point => max (H1Graph.fnL function.val point - level) 0) ∧
      H1Graph.fnL truncation.val =ᵐ[measure]
        (fun point => max (H1Graph.fnL function.val point - level) 0) ∧
      H1Graph.gradL truncation.val =ᵐ[volume.restrict region]
        (fun point => if level < H1Graph.fnL function.val point then
          H1Graph.gradL function.val point else 0) ∧
      ellipticity * ‖H1Graph.gradL truncation.val‖ ^ (2 : ℕ) ≤
        ∫ point, H1Graph.fnL truncation.val point ∂measure := by
  obtain ⟨truncation, htruncation, hvalue, hgradient⟩ :=
    H1Graph.exists_mem_H01_posPart_sub_const hregion function.property hlevel
  let test : H1Graph.H01 volume region := ⟨truncation, htruncation⟩
  refine ⟨test, hvalue, habsolutelyContinuous.ae_le hvalue, hgradient, ?_⟩
  let flux := BoundedL2Multiplier.field coefficient hmeasurable bound hbound
    (H1Graph.gradL function.val)
  have hproduct : Integrable (fun point =>
      inner ℝ (coefficient point (H1Graph.gradL function.val point))
        (H1Graph.gradL test.val point)) (volume.restrict region) := by
    apply (L2.integrable_inner (𝕜 := ℝ) flux (H1Graph.gradL test.val)).congr
    filter_upwards [BoundedL2Multiplier.field_ae coefficient hmeasurable bound hbound
      (H1Graph.gradL function.val)] with point hpoint
    rw [hpoint]
  have hgradientSquare : Integrable (fun point => ‖H1Graph.gradL test.val point‖ ^ (2 : ℕ))
      (volume.restrict region) := by
    simpa only [real_inner_self_eq_norm_sq] using
      L2.integrable_inner (𝕜 := ℝ) (H1Graph.gradL test.val) (H1Graph.gradL test.val)
  have hpointwise : ∀ᵐ point ∂volume.restrict region,
      ellipticity * ‖H1Graph.gradL test.val point‖ ^ (2 : ℕ) ≤
        inner ℝ (coefficient point (H1Graph.gradL function.val point))
          (H1Graph.gradL test.val point) := by
    filter_upwards [hgradient, hcoercive] with point hgradientPoint hcoercivePoint
    rw [hgradientPoint]
    split_ifs with hactive
    · exact hcoercivePoint (H1Graph.gradL function.val point)
    · simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, inner_zero_right, le_refl]
  have hnorm : ‖H1Graph.gradL test.val‖ ^ (2 : ℕ) =
      ∫ point in region, ‖H1Graph.gradL test.val point‖ ^ (2 : ℕ) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  calc
    _ = ∫ point in region, ellipticity * ‖H1Graph.gradL test.val point‖ ^ (2 : ℕ) := by
      rw [hnorm, integral_const_mul]
    _ ≤ ∫ point in region,
        inner ℝ (coefficient point (H1Graph.gradL function.val point))
          (H1Graph.gradL test.val point) :=
      integral_mono_ae (hgradientSquare.const_mul ellipticity) hproduct hpointwise
    _ = _ := hequation test

end

end JSPPenrose
