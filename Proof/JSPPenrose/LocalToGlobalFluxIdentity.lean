module

public import JSPPenrose.InverseMetric
public import EllipticPdes.Sobolev.Basic
public import EllipticPdes.Regularity.DifferentiatedEquation
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Local weak flux identities determine the weak identity for every compactly supported test. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem flux_identity_of_local_ball_tests
    (region : Set SpatialPoint)
    (flux : SpatialIndex → L2D region) (forcing : L2D region)
    (hlocal : ∀ point ∈ region, ∃ radius > (0 : ℝ), ball point radius ⊆ region ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball point radius) test →
        (∑ direction, ∫ location in region, flux direction location * partialD direction test location) =
          ∫ location in region, forcing location * test location) :
    ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∑ direction, ∫ location in region, flux direction location * partialD direction test location) =
        ∫ location in region, forcing location * test location := by
  classical
  intro test htest
  choose radius hradius hinside hidentity using fun point : region => hlocal point.val point.property
  have hcover : tsupport test ⊆ ⋃ point : region, ball point.val (radius point) := by
    intro point hpoint
    exact mem_iUnion.mpr ⟨⟨point, htest.tsupport_subset hpoint⟩, mem_ball_self (hradius _)⟩
  obtain ⟨indices, hfiniteCover⟩ := htest.hasCompactSupport.elim_finite_subcover
    (fun point : region => ball point.val (radius point)) (fun _ => isOpen_ball) hcover
  let Index := {point : region // point ∈ indices}
  have hcovered : tsupport test ⊆ ⋃ index : Index, ball index.val.val (radius index.val) := by
    intro point hpoint
    obtain ⟨index, hindex, hmember⟩ := mem_iUnion₂.mp (hfiniteCover hpoint)
    exact mem_iUnion.mpr ⟨⟨index, hindex⟩, hmember⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, SpatialPoint) (isClosed_tsupport test)
    (fun index : Index => ball index.val.val (radius index.val)) (fun _ => isOpen_ball) hcovered
  let localTest := fun index : Index => fun point => partition index point * test point
  have hregular (index : Index) : ContDiff ℝ ∞ (localTest index) :=
    (partition index).contMDiff.contDiff.mul htest.contDiff
  have hsupport (index : Index) : HasCompactSupport (localTest index) :=
    htest.hasCompactSupport.mul_left
  have htestLocal (index : Index) : IsTestFn (ball index.val.val (radius index.val)) (localTest index) :=
    ⟨hregular index, hsupport index, tsupport_mul_subset_left.trans (hsubordinate index)⟩
  have hsum : test = fun point => ∑ index : Index, localTest index point := by
    funext point
    by_cases hpoint : point ∈ tsupport test
    · have hone : ∑ index : Index, partition index point = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one hpoint
      simp only [localTest, ← Finset.sum_mul, hone, one_mul]
    · have hzero := image_eq_zero_of_notMem_tsupport hpoint
      simp only [localTest, hzero, mul_zero, Finset.sum_const_zero]
  have hpartial (direction : SpatialIndex) (point : SpatialPoint) :
      partialD direction test point = ∑ index : Index, partialD direction (localTest index) point := by
    calc
      partialD direction test point = partialD direction (fun location => ∑ index : Index, localTest index location) point :=
        congrArg (fun scalar => partialD direction scalar point) hsum
      _ = _ := by
        simpa only [partialD, partialDerivative, spatialDirection] using partialDerivative_sum Finset.univ
          (fun index _ => (hregular index).differentiable (by simp) point) direction
  have hlocalIntegral (index : Index) :
      (∑ direction, ∫ point in region, flux direction point * partialD direction (localTest index) point) =
        ∫ point in region, forcing point * localTest index point :=
    hidentity index.val (localTest index) (htestLocal index)
  calc
    (∑ direction, ∫ point in region, flux direction point * partialD direction test point) =
        ∑ direction, ∑ index : Index,
          ∫ point in region, flux direction point * partialD direction (localTest index) point := by
      apply Finset.sum_congr rfl
      intro direction _
      simp_rw [hpartial, Finset.mul_sum]
      exact integral_finsetSum _ (fun index _ =>
        integrable_mul_testFn (flux direction) (contDiff_partialD (hregular index) direction)
          (hasCompactSupport_partialD (hsupport index) direction))
    _ = ∑ index : Index, ∑ direction,
        ∫ point in region, flux direction point * partialD direction (localTest index) point := Finset.sum_comm
    _ = ∑ index : Index, ∫ point in region, forcing point * localTest index point :=
      Finset.sum_congr rfl (fun index _ => hlocalIntegral index)
    _ = ∫ point in region, forcing point * (∑ index : Index, localTest index point) := by
      simp_rw [Finset.mul_sum]
      exact (integral_finsetSum _ (fun index _ =>
        integrable_mul_testFn forcing (hregular index) (hsupport index))).symm
    _ = ∫ point in region, forcing point * test point := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point => congrArg (fun value => forcing point * value) (congrFun hsum point).symm

end

end JSPPenrose
