module
public import JSPPenrose.CenteredFrozenComparison

public import PoissonPorts.ConstantHarmonicGraph
public import JSPPenrose.LocalW12Restriction
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The coordinate Laplace form equals the actual vector-gradient pairing. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set
open scoped BigOperators RealInnerProductSpace Topology
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans

theorem laplace_gradient_pairing_test
    (region : Set SpatialPoint) (graph : H1amb region)
    (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
    (∑ row : SpatialIndex, inner ℝ (graph row.succ) (htest.testGraph row.succ)) =
      ∫ point in region, inner ℝ
        (vectorOfClasses (fun row => graph row.succ) point) (gradient test point) := by
  have heach (row : SpatialIndex) :
      inner ℝ (graph row.succ) (htest.testGraph row.succ) =
        ∫ point in region, graph row.succ point * partialD row test point := by
    rw [IsTestFn.testGraph_succ, L2.real_inner_eq_integral]
    apply integral_congr_ae
    filter_upwards [htest.coeFn_partialCls row] with point hp
    rw [hp]
  simp_rw [heach]
  rw [← integral_finsetSum (f := fun row : SpatialIndex => fun point => graph row.succ point * partialD row test point) Finset.univ (fun row _ =>
    (Lp.memLp (graph row.succ)).integrable_mul (htest.memLp_partialD row))]
  apply integral_congr_ae
  filter_upwards [vectorOfClasses_ae (fun row => graph row.succ)] with point hp
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, hp]
  apply Finset.sum_congr rfl
  intro row _
  rw [gradient_coordinate_apply, partialD_eq_partialDerivative,mul_comm]

theorem laplace_h01_pairing_eq_vector_inner
    (region : Set SpatialPoint) (graph : H1amb region) (test : H01 region) :
    (∑ row : SpatialIndex, inner ℝ (graph row.succ) ((test : H1amb region) row.succ)) =
      inner ℝ (vectorOfClasses (fun row => graph row.succ))
        (vectorOfClasses (fun row => (test : H1amb region) row.succ)) := by
  simpa only using (vectorOfClasses_inner
    (fun row => graph row.succ) (fun row => (test : H1amb region) row.succ)).symm

theorem homogeneous_laplace_on_h01_of_tests
    (region : Set SpatialPoint) (graph : H1amb region)
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∫ point in region, inner ℝ
        (vectorOfClasses (fun row => graph row.succ) point) (gradient test point)) = 0) :
    ∀ test : H01 region,
      (∑ row : SpatialIndex, inner ℝ (graph row.succ) ((test : H1amb region) row.succ)) = 0 := by
  have hclosed : IsClosed {value : H1amb region |
      (∑ row : SpatialIndex, inner ℝ (graph row.succ) (value row.succ)) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  intro test
  exact H01_subset_of_isClosed hclosed (fun function hfunction => by
    change (∑ row : SpatialIndex, inner ℝ (graph row.succ) (hfunction.testGraph row.succ)) = 0
    rw [laplace_gradient_pairing_test]
    exact hequation function hfunction) test.property

theorem h01_gradient_pairing_graph_equiv
    (region : Set SpatialPoint) (first second : H01 region) :
    (∫ point in region,
      inner ℝ (H1Graph.gradL (H1Graph.h01Equiv region first).val point)
        (H1Graph.gradL (H1Graph.h01Equiv region second).val point)) =
      ∑ row : SpatialIndex, inner ℝ ((first : H1amb region) row.succ)
        ((second : H1amb region) row.succ) := by
  rw [← L2.inner_def]
  have hfirst : H1Graph.gradL (H1Graph.h01Equiv region first).val =
      vectorOfClasses (fun row => (first : H1amb region) row.succ) := by
    apply Lp.ext
    filter_upwards [DivForm.ae_gradL_h01Equiv region first,
      vectorOfClasses_ae (fun row => (first : H1amb region) row.succ)] with point hp hq
    ext row
    rw [hp row, hq]
  have hsecond : H1Graph.gradL (H1Graph.h01Equiv region second).val =
      vectorOfClasses (fun row => (second : H1amb region) row.succ) := by
    apply Lp.ext
    filter_upwards [DivForm.ae_gradL_h01Equiv region second,
      vectorOfClasses_ae (fun row => (second : H1amb region) row.succ)] with point hp hq
    ext row
    rw [hp row, hq]
  rw [hfirst, hsecond]
  exact vectorOfClasses_inner _ _

end

end JSPPenrose.CompactFlatHessian
