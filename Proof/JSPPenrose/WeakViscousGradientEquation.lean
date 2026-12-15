module

public import JSPPenrose.WeakViscousNondivergence
public import JSPPenrose.WeakHessianSymmetry

/-!
The actual derivative of a bounded H1 viscous flux gives a linear
divergence equation for each original gradient component. Its leading
matrix is the nonlinear gradient Jacobian evaluated at that gradient.
The scalar forcing requires local integrability and contributes a
single coordinate component to the divergence forcing.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.Jang

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open WeakRegularizedSource

def coordinateSpatialFluxVector
    (density : ℝ) (coefficient : CovariantTensor) (vector : SpatialPoint)
    (densityDerivative : SpatialPoint →L[ℝ] ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint →L[ℝ] ℝ)
    (viscosity : ℝ) (direction : SpatialIndex) : SpatialPoint :=
  WithLp.toLp 2 (fun row => coordinateSpatialFluxDerivative density coefficient vector
    densityDerivative coefficientDerivative viscosity (EuclideanSpace.single direction 1) row)

theorem weak_viscous_gradient_equation
    (region : Opens SpatialPoint) [IsFiniteMeasure (volume.restrict (region : Set SpatialPoint))]
    (density : SpatialPoint → ℝ) (coefficient : TensorField)
    (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (densityDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (second : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hdensity : EllipticPdes.HasWeakFDerivOn region density densityDerivative volume)
    (hcoefficient : ∀ row column, EllipticPdes.HasWeakFDerivOn region
      (fun point => coefficient point row column) (coefficientDerivative row column) volume)
    (hfirst : EllipticPdes.HasWeakFDerivOn region function (gradCLM first) volume)
    (hsecond : ∀ row, EllipticPdes.HasWeakFDerivOn region (first row) (second row) volume)
    (hdensityL2 : MemLp densityDerivative 2 (volume.restrict region))
    (hcoefficientL2 : ∀ row column, MemLp (coefficientDerivative row column) 2 (volume.restrict region))
    (hsecondL2 : ∀ row, MemLp (second row) 2 (volume.restrict region))
    (bound : ℝ) (hbound : 1 ≤ bound)
    (hdensityBound : ∀ᵐ point ∂volume.restrict region, |density point| ≤ bound)
    (hcoefficientBound : ∀ row column, ∀ᵐ point ∂volume.restrict region,
      |coefficient point row column| ≤ bound)
    (hfirstBound : ∀ row, ∀ᵐ point ∂volume.restrict region, |first row point| ≤ bound)
    (hsymmetric : ∀ᵐ point ∂volume.restrict region, (Elliptic.matrixCLM (coefficient point)).IsSymmetric)
    (hpositive : ∀ᵐ point ∂volume.restrict region,
      0 ≤ inner ℝ (Elliptic.matrixCLM (coefficient point)
        (WithLp.toLp 2 (fun row => first row point))) (WithLp.toLp 2 (fun row => first row point)))
    (viscosity : ℝ) (source : SpatialPoint → ℝ) (hsource : LocallyIntegrableOn source region volume)
    (hweak : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test →
      HasCompactSupport test → tsupport test ⊆ region →
      (∑ row, ∫ point,
        (weightedViscousCoefficientFlux (density point) (Elliptic.matrixCLM (coefficient point))
          viscosity (WithLp.toLp 2 (fun index => first index point))) row * partialD row test point) =
        ∫ point, source point * test point)
    (direction : SpatialIndex) :
    ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test →
      HasCompactSupport test → tsupport test ⊆ region →
      (∫ point in region, inner ℝ
        (coordinateViscousPrincipal (density point) (coefficient point)
            (WithLp.toLp 2 (fun row => first row point)) viscosity
            (WithLp.toLp 2 (fun index => second direction point (EuclideanSpace.single index 1))) +
          coordinateSpatialFluxVector (density point) (coefficient point)
            (WithLp.toLp 2 (fun row => first row point)) (densityDerivative point)
            (fun row column => coefficientDerivative row column point) viscosity direction +
          source point • EuclideanSpace.single direction 1)
        (gradient test point)) = 0 := by
  classical
  let vector : SpatialPoint → SpatialPoint := fun point => WithLp.toLp 2 (fun row => first row point)
  let flux : SpatialIndex → SpatialPoint → ℝ := fun row point =>
    weightedViscousCoefficientFlux (density point) (Elliptic.matrixCLM (coefficient point))
      viscosity (vector point) row
  let derivative := coordinateViscousFluxWeakDerivative density coefficient vector densityDerivative
    coefficientDerivative second viscosity
  have hflux (row : SpatialIndex) : EllipticPdes.HasWeakFDerivOn region (flux row) (derivative row) volume :=
    (bounded_coordinate_flux_hasWeakFDerivOn region density coefficient vector densityDerivative
      coefficientDerivative second hdensity hcoefficient
      (fun row => by simpa only [vector, PiLp.toLp_apply] using hsecond row)
      hdensityL2 hcoefficientL2 hsecondL2 bound hbound hdensityBound hcoefficientBound
      (fun row => by simpa only [vector, PiLp.toLp_apply] using hfirstBound row)
      hpositive viscosity row).1
  intro test htest hcompact hsupport
  have hsymmetry : ∀ᵐ point ∂volume.restrict region, ∀ row,
      second row point (EuclideanSpace.single direction 1) =
        second direction point (EuclideanSpace.single row 1) :=
    ae_all_iff.mpr (fun row => weak_hessian_symmetry region function first second hfirst hsecond row direction)
  have hsplit : (fun point =>
      WithLp.toLp 2 (fun row => derivative row point (EuclideanSpace.single direction 1)))
      =ᵐ[volume.restrict region] fun point =>
        coordinateViscousPrincipal (density point) (coefficient point) (vector point) viscosity
          (WithLp.toLp 2 (fun row => second direction point (EuclideanSpace.single row 1))) +
        coordinateSpatialFluxVector (density point) (coefficient point) (vector point)
          (densityDerivative point) (fun row column => coefficientDerivative row column point)
          viscosity direction := by
    filter_upwards [hsymmetric, hpositive, hsymmetry] with point hsymmetricPoint hpositivePoint hsymmetryPoint
    have hrow (row : SpatialIndex) := coordinateViscousFluxWeakDerivative_split density coefficient vector
      densityDerivative coefficientDerivative second viscosity point (EuclideanSpace.single direction 1) row
      hsymmetricPoint hpositivePoint
    have hvector : (WithLp.toLp 2 (fun row => second row point (EuclideanSpace.single direction 1)) : SpatialPoint) =
        WithLp.toLp 2 (fun row => second direction point (EuclideanSpace.single row 1)) := by
      ext row
      exact hsymmetryPoint row
    ext row
    simpa only [derivative, coordinateViscousPrincipal, coordinateSpatialFluxVector, PiLp.toLp_apply,
      PiLp.add_apply, ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, hvector] using hrow row
  have hdifferentiated := differentiated_weak_flux_vector_equation region flux derivative hflux source hsource
    hweak direction test htest hcompact hsupport
  have hwhole : (∫ point, inner ℝ
      ((WithLp.toLp 2 (fun row => derivative row point (EuclideanSpace.single direction 1)) : SpatialPoint) +
        source point • EuclideanSpace.single direction 1) (gradient test point)) =
      ∫ point in region, inner ℝ
        ((WithLp.toLp 2 (fun row => derivative row point (EuclideanSpace.single direction 1)) : SpatialPoint) +
          source point • EuclideanSpace.single direction 1) (gradient test point) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro point hpoint
    have hzero : fderiv ℝ test point = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hpoint (hsupport h))
    simp only [gradient, hzero, map_zero, inner_zero_right]
  rw [hwhole] at hdifferentiated
  refine (integral_congr_ae ?_).trans hdifferentiated
  filter_upwards [hsplit] with point hpoint
  exact congrArg (fun value : SpatialPoint => inner ℝ (value + source point • EuclideanSpace.single direction 1)
    (gradient test point)) hpoint.symm

end

end JSPPenrose.Jang
