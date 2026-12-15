module

public import JSPPenrose.FrozenGradientResidual

/-!
A constant vector pairs to zero with the weak gradient of any H01
function. The proof starts with genuine test functions and extends
through the existing H01 closure.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans

theorem integral_partial_test_eq_zero
    {dimension : ℕ} (region : Opens (EuclideanSpace ℝ (Fin dimension)))
    (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (htest : IsTestFn region test)
    (direction : Fin dimension) : (∫ point in region, partialD direction test point) = 0 := by
  have hconstant : EllipticPdes.HasWeakFDerivOn region
      (fun _ : EuclideanSpace ℝ (Fin dimension) => (1 : ℝ)) (fun _ => 0) volume := by
    have eqF : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin dimension) => (1 : ℝ)) =
        fun _ => 0 := funext fun x => (hasFDerivAt_const (1 : ℝ) x).fderiv
    simpa only [eqF] using
      (EllipticPdes.hasWeakFDerivOn_fderiv (Ω := region) (μ := volume)
        (u := fun _ : EuclideanSpace ℝ (Fin dimension) => (1 : ℝ)) contDiffOn_const)
  have hintegral := (hconstant (EuclideanSpace.single direction 1)).integral_eq
    htest.contDiff htest.hasCompactSupport htest.tsupport_subset
  have hwhole : (∫ point, partialD direction test point) = 0 := by
    simpa only [partialD, smul_eq_mul, mul_one, ContinuousLinearMap.zero_apply, mul_zero, integral_zero, neg_zero]
      using hintegral
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hwhole
  · intro point hpoint
    change fderiv ℝ test point (EuclideanSpace.single direction 1) = 0
    simp only [fderiv_of_notMem_tsupport ℝ (fun h => hpoint (htest.tsupport_subset h)),
      ContinuousLinearMap.zero_apply]

def constantFluxClasses {dimension : ℕ}
    (region : Set (EuclideanSpace ℝ (Fin dimension))) [IsFiniteMeasure (volume.restrict region)]
    (constant : EuclideanSpace ℝ (Fin dimension)) : Fin dimension → L2D region :=
  fun index => (memLp_const (p := (2 : ℝ≥0∞)) (constant index)).toLp (fun _ => constant index)

theorem constant_flux_pairing_eq_zero
    {dimension : ℕ} (region : Opens (EuclideanSpace ℝ (Fin dimension)))
    [IsFiniteMeasure (volume.restrict (region : Set (EuclideanSpace ℝ (Fin dimension))))]
    (constant : EuclideanSpace ℝ (Fin dimension)) :
    ∀ test : H01 (region : Set (EuclideanSpace ℝ (Fin dimension))),
      (∑ index, inner ℝ (constantFluxClasses region constant index)
        ((test : H1amb region) index.succ)) = 0 := by
  have htest (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (htest : IsTestFn region test) :
      (∑ index, inner ℝ (constantFluxClasses region constant index) (htest.testGraph index.succ)) =
        inner ℝ (0 : L2D (region : Set (EuclideanSpace ℝ (Fin dimension)))) (htest.testGraph 0) := by
    rw [inner_zero_left]
    apply Finset.sum_eq_zero
    intro index _
    rw [L2.real_inner_eq_integral]
    have hpoint : (fun point => constantFluxClasses region constant index point * htest.testGraph index.succ point)
        =ᵐ[volume.restrict region] fun point => constant index * partialD index test point := by
      filter_upwards [(memLp_const (p := (2 : ℝ≥0∞)) (constant index)).coeFn_toLp,
        htest.coeFn_partialCls index] with point hconstant hpartial
      change constantFluxClasses region constant index point = constant index at hconstant
      rw [hconstant, IsTestFn.testGraph_succ, hpartial]
    rw [integral_congr_ae hpoint, integral_const_mul, integral_partial_test_eq_zero region test htest index,
      mul_zero]
  intro test
  have completed := @weak_form_of_test_functions dimension
    (region : Set (EuclideanSpace ℝ (Fin dimension))) (constantFluxClasses region constant) 0 htest
  simpa only [inner_zero_left] using completed test

theorem shifted_frozen_residual_pairing
    (region : Opens SpatialPoint) [IsFiniteMeasure (volume.restrict (region : Set SpatialPoint))]
    (matrix : CovariantTensor) (graph : H1amb region)
    (flux forcing : SpatialIndex → L2D region) (forcingCenter : SpatialPoint)
    (hequation : ∀ test : H01 (region : Set SpatialPoint),
      (∑ index, inner ℝ (flux index) ((test : H1amb region) index.succ)) =
        ∑ index, inner ℝ (forcing index) ((test : H1amb region) index.succ)) :
    ∀ test : H01 (region : Set SpatialPoint),
      (∑ row, ∑ column, matrix row column * inner ℝ (graph row.succ)
        ((test : H1amb region) column.succ)) =
      ∑ index, inner ℝ
        (constantGradientFlux matrix graph index - flux index + forcing index -
          constantFluxClasses region forcingCenter index)
        ((test : H1amb region) index.succ) := by
  intro test
  simp only [inner_sub_left, inner_add_left, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    constantGradientFlux_pairing, hequation test, constant_flux_pairing_eq_zero region forcingCenter test]
  ring

end

end JSPPenrose.CompactFlatHessian
