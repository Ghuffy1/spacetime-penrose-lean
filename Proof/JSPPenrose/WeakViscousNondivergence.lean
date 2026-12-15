module

public import JSPPenrose.ViscousFluxDerivativeSplit
public import JSPPenrose.WeakDivergenceRealization

/-!
The actual weak viscous coordinate flux equation yields a strong
nondivergence identity almost everywhere. Its principal matrix is the
true gradient Jacobian, and its residual is the explicit spatial
coefficient derivative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.Jang

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding
open WeakRegularizedSource

def coordinateViscousPrincipal
    (density : ℝ) (coefficient : CovariantTensor) (vector : SpatialPoint)
    (viscosity : ℝ) : SpatialPoint →L[ℝ] SpatialPoint :=
  density • (coefficientPrincipal (Elliptic.matrixCLM coefficient) vector +
    viscosity • Elliptic.matrixCLM coefficient)

def coordinateSpatialFluxDivergence
    (density : ℝ) (coefficient : CovariantTensor) (vector : SpatialPoint)
    (densityDerivative : SpatialPoint →L[ℝ] ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint →L[ℝ] ℝ)
    (viscosity : ℝ) : ℝ :=
  ∑ row : SpatialIndex, coordinateSpatialFluxDerivative density coefficient vector
    densityDerivative coefficientDerivative viscosity (EuclideanSpace.single row 1) row

theorem weak_viscous_nondivergence_identity
    (region : Opens SpatialPoint) [IsFiniteMeasure (volume.restrict (region : Set SpatialPoint))]
    (density : SpatialPoint → ℝ) (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (densityDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hdensity : EllipticPdes.HasWeakFDerivOn region density densityDerivative volume)
    (hcoefficient : ∀ row column, EllipticPdes.HasWeakFDerivOn region
      (fun point => coefficient point row column) (coefficientDerivative row column) volume)
    (hvector : ∀ row, EllipticPdes.HasWeakFDerivOn region
      (fun point => vector point row) (vectorDerivative row) volume)
    (hdensityL2 : MemLp densityDerivative 2 (volume.restrict region))
    (hcoefficientL2 : ∀ row column, MemLp (coefficientDerivative row column) 2 (volume.restrict region))
    (hvectorL2 : ∀ row, MemLp (vectorDerivative row) 2 (volume.restrict region))
    (bound : ℝ) (hbound : 1 ≤ bound)
    (hdensityBound : ∀ᵐ point ∂volume.restrict region, |density point| ≤ bound)
    (hcoefficientBound : ∀ row column, ∀ᵐ point ∂volume.restrict region,
      |coefficient point row column| ≤ bound)
    (hvectorBound : ∀ row, ∀ᵐ point ∂volume.restrict region, |vector point row| ≤ bound)
    (hsymmetric : ∀ᵐ point ∂volume.restrict region, (Elliptic.matrixCLM (coefficient point)).IsSymmetric)
    (hpositive : ∀ᵐ point ∂volume.restrict region,
      0 ≤ inner ℝ (Elliptic.matrixCLM (coefficient point) (vector point)) (vector point))
    (viscosity : ℝ) (source : SpatialPoint → ℝ) (hsource : LocallyIntegrableOn source region volume)
    (hweak : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test →
      HasCompactSupport test → tsupport test ⊆ region →
      (∫ point, inner ℝ
        (weightedViscousCoefficientFlux (density point) (Elliptic.matrixCLM (coefficient point))
          viscosity (vector point)) (gradient test point)) =
        ∫ point, source point * test point) :
    ∀ᵐ point ∂volume.restrict region,
      (∑ row : SpatialIndex,
        (coordinateViscousPrincipal (density point) (coefficient point) (vector point) viscosity
          (WithLp.toLp 2 (fun index => vectorDerivative index point (EuclideanSpace.single row 1)))) row) =
        -source point - coordinateSpatialFluxDivergence (density point) (coefficient point)
          (vector point) (densityDerivative point) (fun first second => coefficientDerivative first second point)
          viscosity := by
  let flux := fun row point =>
    weightedViscousCoefficientFlux (density point) (Elliptic.matrixCLM (coefficient point))
      viscosity (vector point) row
  let derivative := coordinateViscousFluxWeakDerivative density coefficient vector densityDerivative
    coefficientDerivative vectorDerivative viscosity
  have hflux (row : SpatialIndex) : EllipticPdes.HasWeakFDerivOn region (flux row) (derivative row) volume :=
    (bounded_coordinate_flux_hasWeakFDerivOn region density coefficient vector densityDerivative
      coefficientDerivative vectorDerivative hdensity hcoefficient hvector hdensityL2 hcoefficientL2
      hvectorL2 bound hbound hdensityBound hcoefficientBound hvectorBound hpositive viscosity row).1
  have htestEquation (test : SpatialPoint → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
      (hcompact : HasCompactSupport test) (hsupport : tsupport test ⊆ region) :
      (∑ row, ∫ point, flux row point * partialD row test point) =
        ∫ point, source point * test point := by
    have hpartialContinuous (row : SpatialIndex) : Continuous (partialD row test) :=
      (htest.continuous_fderiv (by simp)).clm_apply continuous_const
    have hterm (row : SpatialIndex) : Integrable (fun point => flux row point * partialD row test point) := by
      have h := (hflux row 0).locallyIntegrableOn_fun.integrable_smul_of_tsupport_subset
        (hpartialContinuous row) (hcompact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single row 1))
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single row 1)).trans hsupport)
      simpa only [partialD, smul_eq_mul, mul_comm] using h
    rw [← integral_finsetSum _ (fun row _ => hterm row)]
    have hinner (point : SpatialPoint) :
        (∑ row, flux row point * partialD row test point) =
          inner ℝ (weightedViscousCoefficientFlux (density point) (Elliptic.matrixCLM (coefficient point))
            viscosity (vector point)) (gradient test point) := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      apply Finset.sum_congr rfl
      intro row _
      rw [gradient_coordinate_apply]
      rfl
    rw [show (fun point => ∑ row, flux row point * partialD row test point) =
        (fun point => inner ℝ (weightedViscousCoefficientFlux (density point)
          (Elliptic.matrixCLM (coefficient point)) viscosity (vector point)) (gradient test point)) from funext hinner]
    exact hweak test htest hcompact hsupport
  have hdivergence := strong_divergence_of_weak_flux region flux derivative hflux source hsource htestEquation
  filter_upwards [hdivergence, hsymmetric, hpositive] with point hdivergencePoint hsymmetricPoint hpositivePoint
  have hsum : (∑ row, derivative row point (EuclideanSpace.single row 1)) =
      (∑ row : SpatialIndex,
        (coordinateViscousPrincipal (density point) (coefficient point) (vector point) viscosity
          (WithLp.toLp 2 (fun index => vectorDerivative index point (EuclideanSpace.single row 1)))) row) +
      coordinateSpatialFluxDivergence (density point) (coefficient point) (vector point)
        (densityDerivative point) (fun first second => coefficientDerivative first second point) viscosity := by
    simp only [coordinateSpatialFluxDivergence, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro row _
    have hsplit := coordinateViscousFluxWeakDerivative_split density coefficient vector densityDerivative
      coefficientDerivative vectorDerivative viscosity point (EuclideanSpace.single row 1) row
      hsymmetricPoint hpositivePoint
    simpa only [derivative, coordinateViscousPrincipal, ContinuousLinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul] using hsplit
  rw [hsum] at hdivergencePoint
  linarith

end

end JSPPenrose.Jang
