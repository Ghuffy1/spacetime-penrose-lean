module

public import JSPPenrose.BoundedL2Multiplier
public import JSPPenrose.H01BallPoincare
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The actual Dirichlet form of a bounded measurable coefficient field on a ball. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JSPPenrose.MeasurableDirichletForm

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

def gradientMap (region : Set (EuclideanSpace ℝ (Fin dimension))) :
    H1Graph.H01 volume region →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region) :=
  H1Graph.gradL.comp (H1Graph.H01 volume region).subtypeL

def form
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict region))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ bound) :
    H1Graph.H01 volume region →L[ℝ] H1Graph.H01 volume region →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp
    ((BoundedL2Multiplier.field coefficient hmeasurable bound hbound).comp (gradientMap region))
    (gradientMap region)

theorem form_apply
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict region))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ bound)
    (function test : H1Graph.H01 volume region) :
    form coefficient hmeasurable bound hbound function test =
      ∫ point in region, inner ℝ (coefficient point (H1Graph.gradL function.val point))
        (H1Graph.gradL test.val point) := by
  change inner ℝ
    (BoundedL2Multiplier.field coefficient hmeasurable bound hbound (H1Graph.gradL function.val))
    (H1Graph.gradL test.val) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedL2Multiplier.field_ae coefficient hmeasurable bound hbound
    (H1Graph.gradL function.val)] with point hpoint
  rw [hpoint]

theorem form_coercive_on_ball
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict (ball center radius)))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ bound)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ᵐ point ∂volume.restrict (ball center radius),
      ∀ vector : EuclideanSpace ℝ (Fin 3), ellipticity * ‖vector‖ ^ (2 : ℕ) ≤
        inner ℝ (coefficient point vector) vector) :
    IsCoercive (form coefficient hmeasurable bound hbound) := by
  let normFactor := 1 + 2 * radius ^ (2 : ℕ)
  have hnormFactor : 0 < normFactor := by dsimp only [normFactor]; positivity
  refine ⟨ellipticity / normFactor, div_pos hellipticity hnormFactor, ?_⟩
  intro function
  have hpoincare := h01_ball_poincare center radius function
  have hnorm : ‖function.val‖ ^ (2 : ℕ) ≤ normFactor * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) := by
    rw [H1Graph.norm_sq_eq]
    dsimp only [normFactor]
    rw [add_mul, one_mul]
    linarith only [hpoincare]
  have hgradient := L2.integrable_inner (𝕜 := ℝ)
    (H1Graph.gradL function.val) (H1Graph.gradL function.val)
  have hgradientSquare : Integrable (fun point => ‖H1Graph.gradL function.val point‖ ^ (2 : ℕ))
      (volume.restrict (ball center radius)) := by
    simpa only [real_inner_self_eq_norm_sq] using hgradient
  let hflux := BoundedL2Multiplier.field coefficient hmeasurable bound hbound
    (H1Graph.gradL function.val)
  have hproduct : Integrable (fun point =>
      inner ℝ (coefficient point (H1Graph.gradL function.val point))
        (H1Graph.gradL function.val point)) (volume.restrict (ball center radius)) := by
    apply (L2.integrable_inner (𝕜 := ℝ) hflux (H1Graph.gradL function.val)).congr
    filter_upwards [BoundedL2Multiplier.field_ae coefficient hmeasurable bound hbound
      (H1Graph.gradL function.val)] with point hpoint
    change inner ℝ (BoundedL2Multiplier.field coefficient hmeasurable bound hbound (H1Graph.gradL function.val) point) _ = _
    rw [hpoint]
  have hintegral : ellipticity * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) ≤
      form coefficient hmeasurable bound hbound function function := by
    rw [form_apply]
    have hnormIdentity : ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) =
        ∫ point in ball center radius, ‖H1Graph.gradL function.val point‖ ^ (2 : ℕ) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [hnormIdentity, ← integral_const_mul]
    apply integral_mono_ae (hgradientSquare.const_mul ellipticity) hproduct
    filter_upwards [hcoercive] with point hpoint
    exact hpoint (H1Graph.gradL function.val point)
  calc
    _ = (ellipticity / normFactor) * ‖function.val‖ ^ (2 : ℕ) := by
      change (ellipticity / normFactor) * ‖function.val‖ * ‖function.val‖ = _
      ring
    _ ≤ (ellipticity / normFactor) *
        (normFactor * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hnorm (div_pos hellipticity hnormFactor).le
    _ = ellipticity * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) := by
      field_simp [hnormFactor.ne']
    _ ≤ _ := hintegral

theorem exists_dirichlet_solution
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict (ball center radius)))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ bound)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ᵐ point ∂volume.restrict (ball center radius),
      ∀ vector : EuclideanSpace ℝ (Fin 3), ellipticity * ‖vector‖ ^ (2 : ℕ) ≤
        inner ℝ (coefficient point vector) vector)
    (source : H1Graph.H01 volume (ball center radius) →L[ℝ] ℝ) :
    ∃ function : H1Graph.H01 volume (ball center radius), ∀ test,
      (∫ point in ball center radius,
        inner ℝ (coefficient point (H1Graph.gradL function.val point))
          (H1Graph.gradL test.val point)) = source test := by
  let coercive := form_coercive_on_ball center radius coefficient hmeasurable bound hbound
    ellipticity hellipticity hcoercive
  let represented := (InnerProductSpace.toDual ℝ (H1Graph.H01 volume (ball center radius))).symm source
  let function := coercive.continuousLinearEquivOfBilin.symm represented
  refine ⟨function, ?_⟩
  intro test
  rw [← form_apply coefficient hmeasurable bound hbound,
    ← coercive.continuousLinearEquivOfBilin_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  exact InnerProductSpace.toDual_symm_apply

end

end JSPPenrose.MeasurableDirichletForm
