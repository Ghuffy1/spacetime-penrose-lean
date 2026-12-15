module

public import JSPPenrose.LinearAffineDivergence
public import JSPPenrose.LocalEllipticRestriction

/-! Divergence-free forcing approximations survive affine normalization. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem affine_divergence_free_approximations
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (origin : SpatialPoint)
    (domain normalized : Set SpatialPoint) (hdomain : IsOpen domain) (hnormalized : IsOpen normalized)
    (himage : linearAffineHomeomorph linear origin '' normalized ⊆ domain)
    (forcing : Lp SpatialPoint 2 (volume.restrict domain))
    (transformed : Lp SpatialPoint 2 (volume.restrict normalized))
    (htransformed : transformed =ᵐ[volume.restrict normalized] fun point =>
      linear.symm (forcing (linearAffineHomeomorph linear origin point)))
    (constant exponent : ℝ) (hconstant : 0 ≤ constant) (hexponent : 0 ≤ exponent)
    (happroximation : ∀ center ∈ domain, ∀ radius : ℝ, 0 < radius →
      ∃ reference : Lp SpatialPoint 2 (volume.restrict domain),
        (∀ test : H01 domain,
          inner ℝ reference (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) ∧
        ∀ᵐ point ∂volume.restrict domain, point ∈ ball center radius →
          ‖forcing point - reference point‖ ≤ constant * radius ^ exponent) :
    ∀ center ∈ normalized, ∀ radius : ℝ, 0 < radius → ball center radius ⊆ normalized →
      ∃ reference : Lp SpatialPoint 2 (volume.restrict (ball center radius)),
        (∀ test : H01 (ball center radius),
          inner ℝ reference (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) ∧
        ∀ᵐ point ∂volume.restrict (ball center radius),
          ‖transformed point - reference point‖ ≤
            (‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖ * constant *
              (‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖ + 1) ^ exponent) * radius ^ exponent := by
  intro center hcenter radius hradius hball
  let transform := linearAffineHomeomorph linear origin
  let stretch := ‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖ + 1
  have hstretch : 0 < stretch := by dsimp [stretch]; positivity
  have hcenterDomain : transform center ∈ domain := himage ⟨center, hcenter, rfl⟩
  obtain ⟨originalReference, hweak, herror⟩ := happroximation (transform center) hcenterDomain
    (stretch * radius) (mul_pos hstretch hradius)
  let image := transform '' ball center radius
  have himageSubset : image ⊆ domain := (image_mono hball).trans himage
  have himageOpen : IsOpen image := transform.isOpenMap _ isOpen_ball
  have hreferenceMem : MemLp (originalReference : SpatialPoint → SpatialPoint) 2 (volume.restrict image) :=
    (Lp.memLp originalReference).mono_measure (Measure.restrict_mono himageSubset le_rfl)
  have hpulledMem : MemLp (fun point => linear.symm (originalReference (transform point))) 2
      (volume.restrict (ball center radius)) :=
    (linear.symm : SpatialPoint →L[ℝ] SpatialPoint).comp_memLp'
      (memLp_comp_linearAffineHomeomorph linear origin (ball center radius) hreferenceMem)
  let reference := hpulledMem.toLp (fun point => linear.symm (originalReference (transform point)))
  have hreference : reference =ᵐ[volume.restrict (ball center radius)] fun point =>
      linear.symm (originalReference (transform point)) := hpulledMem.coeFn_toLp
  have hreferenceWeak : ∀ test : H01 (ball center radius),
      inner ℝ reference (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0 := by
    apply vector_flux_equation_of_test_functions reference
    intro test htest
    have hintegral : ∀ current, IsTestFn image current →
        (∫ point in image, inner ℝ (originalReference point) (gradient current point)) = 0 := by
      intro current hcurrent
      have hzero (point : SpatialPoint) (hpoint : point ∉ image) :
          inner ℝ (originalReference point) (gradient current point) = 0 := by
        have hnot : point ∉ tsupport current := fun hmem => hpoint (hcurrent.2.2 hmem)
        simp only [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero, inner_zero_right]
      calc
        _ = ∫ point in domain, inner ℝ (originalReference point) (gradient current point) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
            setIntegral_eq_integral_of_forall_compl_eq_zero
              (fun point hpoint => hzero point (fun hmem => hpoint (himageSubset hmem)))]
        _ = 0 := vector_flux_test_identity originalReference hweak current (hcurrent.mono himageSubset)
    have h := weak_divergence_comp_linearAffine linear origin (ball center radius)
      (originalReference : SpatialPoint → SpatialPoint) hintegral test htest
    exact (integral_congr_ae (hreference.mono fun point hpoint => by rw [hpoint])).trans h
  have herrorImage : ∀ᵐ point ∂volume.restrict image, point ∈ ball (transform center) (stretch * radius) →
      ‖forcing point - originalReference point‖ ≤ constant * (stretch * radius) ^ exponent :=
    ae_restrict_of_ae_restrict_of_subset himageSubset herror
  have herrorPulled : ∀ᵐ point ∂volume.restrict (ball center radius),
      transform point ∈ ball (transform center) (stretch * radius) →
        ‖forcing (transform point) - originalReference (transform point)‖ ≤
          constant * (stretch * radius) ^ exponent := by
    have mapped : ∀ᵐ point ∂(volume.restrict (ball center radius)).map (linearAffineHomeomorph linear origin),
        point ∈ ball (transform center) (stretch * radius) →
        ‖forcing point - originalReference point‖ ≤ constant * (stretch * radius) ^ exponent := by
      rw [map_restrict_linearAffineHomeomorph]
      exact Measure.ae_smul_measure herrorImage _
    exact transform.toMeasurableEquiv.measurableEmbedding.ae_map_iff.mp mapped
  refine ⟨reference, hreferenceWeak, ?_⟩
  filter_upwards [hreference, ae_restrict_of_ae_restrict_of_subset hball htransformed,
    herrorPulled, ae_restrict_mem isOpen_ball.measurableSet] with point href hforce herr hpoint
  have hclose : transform point ∈ ball (transform center) (stretch * radius) := by
    have hbound := (linear : SpatialPoint →L[ℝ] SpatialPoint).dist_le_opNorm point center
    have hstrict : ‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖ * dist point center < stretch * radius := by
      calc
        _ ≤ ‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖ * radius :=
          mul_le_mul_of_nonneg_left hpoint.le (norm_nonneg _)
        _ < stretch * radius := by dsimp [stretch]; nlinarith only [hradius]
    change dist (linear point + origin) (linear center + origin) < stretch * radius
    have hdifference : (linear point + origin) - (linear center + origin) = linear point - linear center := by abel
    simpa only [dist_eq_norm, hdifference] using! hbound.trans_lt hstrict
  rw [href, hforce, ← map_sub]
  calc
    _ ≤ ‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖ *
        ‖forcing (transform point) - originalReference (transform point)‖ :=
      (linear.symm : SpatialPoint →L[ℝ] SpatialPoint).le_opNorm _
    _ ≤ ‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖ *
        (constant * (stretch * radius) ^ exponent) := mul_le_mul_of_nonneg_left (herr hclose) (norm_nonneg _)
    _ = (‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖ * constant *
        (‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖ + 1) ^ exponent) * radius ^ exponent := by
      rw [Real.mul_rpow hstretch.le hradius.le]
      dsimp only [stretch]
      ring

end

end JSPPenrose.NonlinearEvans
