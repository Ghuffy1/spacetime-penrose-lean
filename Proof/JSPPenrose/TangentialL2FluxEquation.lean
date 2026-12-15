module

public import JSPPenrose.SignedTangentialL2Reflection
public import JSPPenrose.WeakFluxDifferentiation
public import JSPPenrose.NonlinearEvansEnergy

/-! A single L2 tangential derivative suffices to differentiate a weak flux equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set NonlinearEvans
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem differentiated_flux_equation_of_L2_tangential_derivatives
    (region : Set SpatialPoint) (direction : SpatialIndex)
    (flux derivative : SpatialIndex → L2D region) (source : L2D region)
    (hderivative : ∀ row, HasWeakDerivOn region direction (flux row) (derivative row))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∑ row : SpatialIndex, ∫ point in region, flux row point * partialD row test point) =
        ∫ point in region, source point * test point) :
    ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∫ point in region, inner ℝ
        (vectorOfClasses derivative point + source point • spatialDirection direction) (gradient test point)) = 0 := by
  intro test htest
  obtain ⟨hpartial, hpartialCompact, hpartialSupport⟩ :=
    isTest_partialD htest.contDiff htest.hasCompactSupport htest.tsupport_subset direction
  have htested := hweak (partialD direction test) ⟨hpartial, hpartialCompact, hpartialSupport⟩
  have hparts (row : SpatialIndex) :
      (∫ point in region, flux row point * partialD row (partialD direction test) point) =
        -(∫ point in region, derivative row point * partialD row test point) := by
    obtain ⟨hrow, hrowCompact, hrowSupport⟩ :=
      isTest_partialD htest.contDiff htest.hasCompactSupport htest.tsupport_subset row
    rw [partialD_partialD_swap htest.contDiff direction row]
    exact hderivative row (partialD row test) hrow hrowCompact hrowSupport
  simp_rw [hparts] at htested
  rw [Finset.sum_neg_distrib] at htested
  have hterm (row : SpatialIndex) : IntegrableOn
      (fun point => derivative row point * partialD row test point) region volume :=
    (Lp.memLp (derivative row)).integrable_mul (htest.memLp_partialD row)
  have hsource : IntegrableOn (fun point => source point * partialD direction test point) region volume :=
    (Lp.memLp source).integrable_mul (htest.memLp_partialD direction)
  have hpointwise :
      (fun point => inner ℝ
        (vectorOfClasses derivative point + source point • spatialDirection direction) (gradient test point))
      =ᵐ[volume.restrict region] fun point =>
        (∑ row : SpatialIndex, derivative row point * partialD row test point) +
          source point * partialD direction test point := by
    filter_upwards [vectorOfClasses_ae derivative] with point hvector
    rw [hvector, inner_add_left, real_inner_smul_left]
    simp only [spatialDirection]
    rw [EuclideanSpace.inner_single_left]
    simp only [PiLp.inner_apply, PiLp.toLp_apply, Real.inner_apply,
      gradient_coordinate_apply, map_one, one_mul, partialD, partialDerivative]
    congr 1
  rw [integral_congr_ae hpointwise,
    integral_add (integrable_finsetSum _ (fun row _ => hterm row)) hsource,
    integral_finsetSum _ (fun row _ => hterm row)]
  linarith only [htested]

end

end JSPPenrose
