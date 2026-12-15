module

public import JSPPenrose.LocalToGlobalFluxIdentity
public import JSPPenrose.ScalarEnergyEstimate
public import EllipticPdes.Embedding.WeakGradient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The local-to-global test identity for an actual vector-valued L2 flux. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem vector_flux_identity_of_local_ball_tests
    (region : Set SpatialPoint) (flux : Lp SpatialPoint 2 (volume.restrict region))
    (forcing : L2D region)
    (hlocal : ∀ point ∈ region, ∃ radius > (0 : ℝ), ball point radius ⊆ region ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball point radius) test →
        (∫ location in region, inner ℝ (flux location) (gradient test location)) =
          ∫ location in region, forcing location * test location) :
    ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∫ location in region, inner ℝ (flux location) (gradient test location)) =
        ∫ location in region, forcing location * test location := by
  have hfluxMem : MemLp (fun point => flux point) 2 (volume.restrict region) := Lp.memLp flux
  let components := fun direction : SpatialIndex =>
    (hfluxMem.eval_piLp direction).toLp (fun point => flux point direction)
  have hcomponents (direction : SpatialIndex) :
      components direction =ᵐ[volume.restrict region] fun point => flux point direction :=
    (hfluxMem.eval_piLp direction).coeFn_toLp
  have hsum (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test) (hsupport : HasCompactSupport test) :
      (∑ direction, ∫ point in region, components direction point * partialD direction test point) =
        ∫ point in region, inner ℝ (flux point) (gradient test point) := by
    rw [← integral_finsetSum _ (fun direction _ =>
      integrable_mul_testFn (components direction) (contDiff_partialD htest direction)
        (hasCompactSupport_partialD hsupport direction))]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hcomponents] with point hpoint
    simp only [hpoint, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
      partialD, partialDerivative, spatialDirection]
  have hlocalComponents : ∀ point ∈ region, ∃ radius > (0 : ℝ), ball point radius ⊆ region ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball point radius) test →
        (∑ direction, ∫ location in region, components direction location * partialD direction test location) =
          ∫ location in region, forcing location * test location := by
    intro point hpoint
    obtain ⟨radius, hradius, hinside, hequation⟩ := hlocal point hpoint
    exact ⟨radius, hradius, hinside, fun test htest =>
      (hsum test htest.contDiff htest.hasCompactSupport).trans (hequation test htest)⟩
  intro test htest
  exact (hsum test htest.contDiff htest.hasCompactSupport).symm.trans
    (flux_identity_of_local_ball_tests region components forcing hlocalComponents test htest)

end

end JSPPenrose
