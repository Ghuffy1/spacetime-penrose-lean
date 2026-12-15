module

public import JSPPenrose.FixedAxisWeakDerivative
public import PoissonPorts.ConstantHarmonicGraph

/-! An actual weak Hessian supplies the scalar Poisson datum of the same H1 graph. -/

@[expose] public section

namespace JSPPenrose.FixedAxis

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open CompactFlatHessian

/-- The positive weak operator is minus the Euclidean Laplacian. -/
def laplaceOperator : FullEllipticOp 3 :=
  constantOperator (1 : CovariantTensor) 1 1 (by norm_num) (by norm_num)
    (by intro row column; by_cases h : row = column <;> simp [Matrix.one_apply, h])
    (by intro vector; simp [Elliptic.matrixCLM, real_inner_self_eq_norm_sq])

/-- The trace identity is integrated using the supplied weak second derivatives. -/
theorem poisson_equation_of_weak_hessian
    (region : Opens SpatialPoint) (graph : H1amb (region : Set SpatialPoint))
    (hgraph : graph ∈ W12 (region : Set SpatialPoint))
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hfirst : ∀ row, (graph row.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] first row)
    (hsecond : ∀ row, EllipticPdes.HasWeakFDerivOn region (first row) (second row) volume)
    (source : L2D (region : Set SpatialPoint))
    (htrace : ∀ᵐ point ∂volume.restrict region,
      (∑ row, second row point (EuclideanSpace.single row 1)) = -source point) :
    IsLocalWeakSolution laplaceOperator (region : Set SpatialPoint) graph source := by
  classical
  refine ⟨hgraph, ?_⟩
  intro test htest
  change pairL (constantOperator (1 : CovariantTensor) 1 1 _ _ _ _)
    (region : Set SpatialPoint) graph htest.testGraph = _
  rw [constant_pairing_eq_sum]
  simp only [Matrix.one_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hparts (row : SpatialIndex) :
      inner ℝ (graph row.succ) (htest.testGraph row.succ) =
        -(∫ point in region, second row point (EuclideanSpace.single row 1) * test point) := by
    calc
      _ = ∫ point in region, first row point * partialD row test point := by
        rw [IsTestFn.testGraph_succ, L2.real_inner_eq_integral]
        apply integral_congr_ae
        filter_upwards [hfirst row, htest.coeFn_partialCls row] with point hvalue hpartial
        rw [hvalue, hpartial]
      _ = ∫ point, first row point * partialD row test point := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        have hzero : fderiv ℝ test point = 0 :=
          fderiv_of_notMem_tsupport ℝ (fun h => hpoint (htest.tsupport_subset h))
        simp only [partialD, hzero, ContinuousLinearMap.zero_apply, mul_zero]
      _ = -(∫ point, second row point (EuclideanSpace.single row 1) * test point) := by
        simpa only [partialD, smul_eq_mul, mul_comm] using
          (hsecond row (EuclideanSpace.single row 1)).integral_eq
            htest.contDiff htest.hasCompactSupport htest.tsupport_subset
      _ = -(∫ point in region,
          second row point (EuclideanSpace.single row 1) * test point) := by
        congr 1
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (htest.tsupport_subset h)), mul_zero]
  have hintegrable (row : SpatialIndex) : Integrable
      (fun point => second row point (EuclideanSpace.single row 1) * test point)
      (volume.restrict region) := by
    apply Integrable.integrableOn
    simpa only [smul_eq_mul, mul_comm] using
      (hsecond row (EuclideanSpace.single row 1)).locallyIntegrableOn
        |>.integrable_smul_of_tsupport_subset
          htest.contDiff.continuous htest.hasCompactSupport htest.tsupport_subset
  simp_rw [hparts]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun row _ => hintegrable row),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [htrace] with point hpoint
  rw [← Finset.sum_mul, hpoint]
  ring

/-- A measurable axial coefficient produces an L2 Poisson datum controlled by one Hessian row. -/
theorem exists_fixed_axis_poisson_source
    (region : Opens SpatialPoint) (graph : H1amb (region : Set SpatialPoint))
    (hgraph : graph ∈ W12 (region : Set SpatialPoint))
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hfirst : ∀ row, (graph row.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] first row)
    (hsecond : ∀ row, EllipticPdes.HasWeakFDerivOn region (first row) (second row) volume)
    (axis : SpatialIndex)
    (hrow : ∀ column, MemLp (fun point => second axis point (EuclideanSpace.single column 1))
      2 (volume.restrict region))
    (coefficient : SpatialPoint → ℝ)
    (hcoefficient : AEStronglyMeasurable coefficient (volume.restrict region))
    (hrange : ∀ᵐ point ∂volume.restrict region, 0 ≤ coefficient point ∧ coefficient point ≤ 1)
    (hequation : ∀ᵐ point ∂volume.restrict region,
      (∑ row, second row point (EuclideanSpace.single row 1)) +
        (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) = 0) :
    ∃ source : L2D (region : Set SpatialPoint),
      ((source : SpatialPoint → ℝ) =ᵐ[volume.restrict region] fun point =>
        (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1)) ∧
      IsLocalWeakSolution laplaceOperator (region : Set SpatialPoint) graph source ∧
      ‖source‖ ^ 2 ≤ ∫ point in region,
        ∑ column : SpatialIndex, (second axis point (EuclideanSpace.single column 1)) ^ 2 := by
  classical
  have hweightBound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point - 1‖ ≤ 1 := by
    filter_upwards [hrange] with point hpoint
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hpoint.2)]
    linarith [hpoint.1]
  have hweight : MemLp (fun point => coefficient point - 1) ∞ (volume.restrict region) :=
    memLp_top_of_bound (hcoefficient.sub aestronglyMeasurable_const) 1 hweightBound
  let sourceValue := fun point =>
    (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1)
  have hsource : MemLp sourceValue 2 (volume.restrict region) := hweight.fun_mul (hrow axis)
  let source := hsource.toLp sourceValue
  have hsourceAE : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict region] sourceValue :=
    hsource.coeFn_toLp
  refine ⟨source, hsourceAE, poisson_equation_of_weak_hessian region graph hgraph first second
    hfirst hsecond source ?_, ?_⟩
  · filter_upwards [hequation, hsourceAE] with point hpoint hsourcePoint
    rw [hsourcePoint]
    change (∑ row, second row point (EuclideanSpace.single row 1)) =
      -((coefficient point - 1) * second axis point (EuclideanSpace.single axis 1))
    linarith
  · rw [L2.norm_sq_eq_integral_sq]
    have hintegrable (column : SpatialIndex) : Integrable
        (fun point => (second axis point (EuclideanSpace.single column 1)) ^ 2)
        (volume.restrict region) := by
      have h := (memLp_two_iff_integrable_sq_norm (hrow column).aestronglyMeasurable).mp (hrow column)
      simpa only [Real.norm_eq_abs, sq_abs] using h
    apply integral_mono_ae (L2.integrable_sq source)
      (integrable_finsetSum _ (fun column _ => hintegrable column))
    filter_upwards [hsourceAE, hweightBound] with point hsourcePoint hweightPoint
    rw [hsourcePoint]
    rw [Real.norm_eq_abs] at hweightPoint
    have haxial : sourceValue point ^ 2 ≤
        (second axis point (EuclideanSpace.single axis 1)) ^ 2 := by
      apply sq_le_sq.mpr
      change |(coefficient point - 1) * second axis point (EuclideanSpace.single axis 1)| ≤ _
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hweightPoint
        (abs_nonneg (second axis point (EuclideanSpace.single axis 1)))
    exact haxial.trans (Finset.single_le_sum (fun column _ => sq_nonneg
      (second axis point (EuclideanSpace.single column 1))) (Finset.mem_univ axis))

end

end JSPPenrose.FixedAxis
