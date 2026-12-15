module
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import JSPPenrose.FaceCenteredOddFlux
public import JSPPenrose.DirichletReflectedVectorL2

/-! The original upper Dirichlet flux equation gives a full-ball vector
equation for its actual odd scalar and signed vector extensions. -/

@[expose] public section

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity NeumannReflection

theorem odd_vector_weak_equation_of_local_L2_tests
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (flux : SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (source : L2D (openUpperHalfBall normal base radius))
    (hlocal : ∀ test : SpatialPoint → ℝ,
      IsTestFn (openUpperHalfBall normal base radius) test →
        (∑ column, ∫ point in openUpperHalfBall normal base radius,
          flux column point * partialD column test point) =
          ∫ point in openUpperHalfBall normal base radius, source point * test point) :
    let hupper := (isOpen_openUpperHalfBall normal base radius).measurableSet
    ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
      (∫ point in ball base radius,
        inner ℝ
          (WithLp.toLp 2 (fun row : SpatialIndex =>
            signedExtension normal (-reflectionSign normal row)
              (extendL2 hupper (flux row)) point))
          (gradient test point)) =
        ∫ point in ball base radius,
          signedExtension normal (-1) (extendL2 hupper source) point * test point := by
  dsimp only
  let hupper := (isOpen_openUpperHalfBall normal base radius).measurableSet
  intro test htest
  have h := odd_flux_identity_of_local_L2_tests_at_face_center normal base hbase radius
    flux source hlocal test htest
  have hterm (row : SpatialIndex) : IntegrableOn (fun point =>
      signedExtension normal (-reflectionSign normal row)
        (extendL2 hupper (flux row)) point * partialD row test point)
      (ball base radius) volume :=
    (memLp_signedExtension_on_ball normal _ radius base hbase
      ((Lp.memLp (extendL2 hupper (flux row))).mono_measure Measure.restrict_le_self)).integrable_mul
        (htest.memLp_partialD row)
  have hleft : (∑ row, ∫ point,
      signedExtension normal (-reflectionSign normal row)
        (extendL2 hupper (flux row)) point * partialD row test point) =
      ∫ point in ball base radius,
        inner ℝ
          (WithLp.toLp 2 (fun row : SpatialIndex =>
            signedExtension normal (-reflectionSign normal row)
              (extendL2 hupper (flux row)) point))
          (gradient test point) := by
    calc
      _ = ∑ row, ∫ point in ball base radius,
          signedExtension normal (-reflectionSign normal row)
            (extendL2 hupper (flux row)) point * partialD row test point := by
        apply Finset.sum_congr rfl
        intro row _
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hp
        have hzero : partialD row test point = 0 := by
          simp only [partialD, fderiv_of_notMem_tsupport ℝ
            (fun hm => hp (htest.tsupport_subset hm)), ContinuousLinearMap.zero_apply]
        rw [hzero, mul_zero]
      _ = ∫ point in ball base radius, ∑ row,
          signedExtension normal (-reflectionSign normal row)
            (extendL2 hupper (flux row)) point * partialD row test point :=
        (integral_finsetSum _ (fun row _ => hterm row)).symm
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by
          simp only [PiLp.inner_apply, PiLp.toLp_apply, Real.inner_apply, gradient_coordinate_apply,
            partialD, partialDerivative, spatialDirection]
  have hright : (∫ point,
      signedExtension normal (-1) (extendL2 hupper source) point * test point) =
      ∫ point in ball base radius,
        signedExtension normal (-1) (extendL2 hupper source) point * test point := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro point hp
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hp (htest.tsupport_subset hm)), mul_zero]
  exact hleft.symm.trans (h.trans hright)

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
