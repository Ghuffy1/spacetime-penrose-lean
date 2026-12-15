import JSPPenrose.ClassicalTraceDivergence
import JSPPenrose.ExhaustionClassicalTrace

/-! A pointwise divergence equation on an open region gives the compact-test identity on that region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes CoupledWarp


theorem test_of_divergence {U : Set SpatialPoint} (ho : IsOpen U) (flux : SpatialPoint → SpatialPoint)
    (s : SpatialPoint → ℝ) (hf : ContDiffOn ℝ 1 flux U)
    (hd : ∀ y ∈ U, (∑ i, partialDerivative i (fun x => flux x i) y) = -s y)
    (φ : SpatialPoint → ℝ) (ht : IsTestFn U φ) :
    (∫ y in U, inner ℝ (flux y) (_root_.gradient φ y)) = ∫ y in U, s y * φ y := by
  obtain ⟨smooth,compact,support⟩ := ht
  have reg (i : SpatialIndex) : ContDiffOn ℝ 1 (fun y => flux y i) U := by
    intro y hy
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp y
      (hf.contDiffAt (ho.mem_nhds hy))).contDiffWithinAt
  have left (i : SpatialIndex) : Integrable (fun y => flux y i * partialD i φ y) volume := by
    apply integrable_of_continuousOn_of_eq_zero_off_compact compact.isCompact support
    · exact (reg i).continuousOn.mul
        (((smooth.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
    intro y hy
    rw [partialD,fderiv_of_notMem_tsupport ℝ hy,zero_apply,mul_zero]
  have right (i : SpatialIndex) :
      Integrable (fun y => partialD i (fun x => flux x i) y * φ y) volume := by
    apply integrable_of_continuousOn_of_eq_zero_off_compact compact.isCompact support
    · exact (((reg i).continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
        continuousOn_const).mul smooth.continuous.continuousOn
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  have sum : (∑ i : SpatialIndex, ∫ y in U, flux y i * partialD i φ y) =
      ∫ y in U, inner ℝ (flux y) (_root_.gradient φ y) := by
    rw [← integral_finsetSum _ (fun i _ => (left i).integrableOn)]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [PiLp.inner_apply,Real.inner_apply,gradient_coordinate_apply,← partialD_eq_partialDerivative])
  rw [← sum]
  simp_rw [setIntegral_mul_partialD_eq_neg ho (reg _) smooth compact support]
  rw [Finset.sum_neg_distrib,← integral_finsetSum _ (fun i _ => (right i).integrableOn),← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  simp only [← Finset.sum_mul,partialD_eq_partialDerivative,hd y hy,neg_mul,neg_neg]

end JSPPenrose.FixedProfileJet.ExhaustionData
