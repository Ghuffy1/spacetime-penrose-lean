module

public import JSPPenrose.GreenPartitionCancellation
public import JSPPenrose.ScalarSurfaceFluxBound
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Integration of a finite smooth partition against a surface flux. Each
factor is bounded by one. The boundary fluxes are integrable for the
actual unit normal fields, and the partition reconstructs their integral.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance surfacePartitionMeasurableSpace : MeasurableSpace M := borel M
local instance surfacePartitionBorelSpace : BorelSpace M := ⟨rfl⟩

theorem integrable_partition_mul
    {index : Type*} [Fintype index] {covered region : Set M}
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M covered)
    {measure : Measure M} {function : M → ℝ}
    (hfunction : IntegrableOn function region measure) (i : index) :
    IntegrableOn (fun point => partition i point * function point) region measure := by
  apply hfunction.bdd_mul (partition i).contMDiff.continuous.aestronglyMeasurable
  exact Eventually.of_forall fun point => by
    rw [Real.norm_eq_abs, abs_of_nonneg (partition.nonneg i point)]
    exact partition.le_one i point

theorem sum_partition_integral
    {index : Type*} [Fintype index] {covered region : Set M}
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M covered)
    {measure : Measure M} {function : M → ℝ}
    (hregion : MeasurableSet region) (hcovered : region ⊆ covered)
    (hfunction : IntegrableOn function region measure) :
    (∑ i, ∫ point in region, partition i point * function point ∂measure) =
      ∫ point in region, function point ∂measure := by
  rw [← integral_finsetSum Finset.univ
    (fun i _ => integrable_partition_mul partition hfunction i)]
  apply setIntegral_congr_fun hregion
  intro point hpoint
  have hsum : ∑ i, partition i point = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one (hcovered hpoint)
  change (∑ i, partition i point * function point) = function point
  rw [← Finset.sum_mul, hsum, one_mul]

namespace SmoothInitialData

theorem originalBoundaryOutwardFluxDensity_integrable
    (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    IntegrableOn (data.originalBoundaryOutwardFluxDensity function)
      ((𝓡∂ 3).boundary M) data.surfaceAreaMeasure := by
  have hnormal := data.closedSurface_normalDerivative_integrable
    data.boundarySurface data.boundaryUnitNormal function hfunction
  have hnegative : IntegrableOn
      (fun point => -mvfderiv (I := 𝓡∂ 3) function point
        (data.surfaceNormalExtension data.boundarySurface data.boundaryUnitNormal point))
      ((𝓡∂ 3).boundary M) data.surfaceAreaMeasure := hnormal.neg
  apply hnegative.congr_fun _ data.compact_boundary.isClosed.measurableSet
  intro point hpoint
  simp only [originalBoundaryOutwardFluxDensity, surfaceNormalExtension,
    boundarySurface_carrier, dif_pos hpoint]

theorem integral_weighted_flux_eq_zero_of_disjoint_support
    (data : SmoothInitialData M) (test function : M → ℝ) {region : Set M}
    (hdisjoint : Disjoint (tsupport test) region) :
    (∫ point in region, test point * function point ∂data.surfaceAreaMeasure) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro point hpoint
  have houtside : point ∉ tsupport test := fun hsupport =>
    Set.disjoint_left.mp hdisjoint hsupport hpoint
  rw [image_eq_zero_of_notMem_tsupport houtside, zero_mul]

end SmoothInitialData

end

end JSPPenrose
