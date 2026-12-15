module

public import JSPPenrose.CompactFlatHessianEstimate
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
The Hessian entries form a finite Euclidean vector. Its squared norm is
the Hessian energy density. A fixed norm-comparison constant transfers a
bound on this vector to the second Frechet derivative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Function
open scoped BigOperators Topology ContDiff NNReal
open EllipticPdes.Sobolev

abbrev HessianEntrySpace := EuclideanSpace ℝ (SpatialIndex × SpatialIndex)

def frobeniusHessian (function : SpatialPoint → ℝ) (point : SpatialPoint) : HessianEntrySpace :=
  WithLp.toLp 2 fun pair => partialD pair.1 (partialD pair.2 function) point

theorem norm_frobeniusHessian_sq (function : SpatialPoint → ℝ) (point : SpatialPoint) :
    ‖frobeniusHessian function point‖ ^ 2 = hessianSquare function point := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [frobeniusHessian, PiLp.toLp_apply, hessianSquare, Fintype.sum_prod_type]

theorem continuousOn_frobeniusHessian
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    (hsmooth : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) function point) :
    ContinuousOn (frobeniusHessian function) region := by
  let coordinate : SpatialPoint → (SpatialIndex × SpatialIndex → ℝ) :=
    fun point pair => partialD pair.1 (partialD pair.2 function) point
  have hcoordinate : ContinuousOn coordinate region := by
    apply continuousOn_pi.mpr
    intro pair point hpoint
    have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD pair.2 function) point := by
      change ContDiffAt ℝ (⊤ : ℕ∞)
        (fun other => fderiv ℝ function other (EuclideanSpace.single pair.2 1)) point
      exact ((hsmooth point hpoint).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    have hsecond : ContDiffAt ℝ (⊤ : ℕ∞) (partialD pair.1 (partialD pair.2 function)) point := by
      change ContDiffAt ℝ (⊤ : ℕ∞)
        (fun other => fderiv ℝ (partialD pair.2 function) other
          (EuclideanSpace.single pair.1 1)) point
      exact (hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    exact hsecond.continuousAt.continuousWithinAt
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : SpatialIndex × SpatialIndex => ℝ)).symm.continuous.comp_continuousOn hcoordinate

def hessianEntryCoordinates :
    (SpatialPoint [×2]→L[ℝ] ℝ) →L[ℝ] HessianEntrySpace :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpatialIndex × SpatialIndex => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun pair =>
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => SpatialPoint) ℝ
        ![spatialDirection pair.1, spatialDirection pair.2])

theorem hessianEntryCoordinates_injective : Injective hessianEntryCoordinates := by
  intro first second hequal
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear
    (fun _ : Fin 2 => (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis)
  intro axes
  have hvalue := congrArg (fun vector : HessianEntrySpace => vector (axes 0, axes 1)) hequal
  have haxes : ![spatialDirection (axes 0), spatialDirection (axes 1)] =
      fun index : Fin 2 => spatialDirection (axes index) := by
    funext index
    fin_cases index <;> rfl
  change first ![spatialDirection (axes 0), spatialDirection (axes 1)] =
    second ![spatialDirection (axes 0), spatialDirection (axes 1)] at hvalue
  rw [haxes] at hvalue
  simpa only [ContinuousMultilinearMap.coe_coe, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis, spatialDirection] using hvalue

theorem hessianEntryCoordinates_iteratedFDeriv
    {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hsmooth : ContDiffAt ℝ 2 function point) :
    hessianEntryCoordinates (iteratedFDeriv ℝ 2 function point) =
      frobeniusHessian function point := by
  apply PiLp.ext
  intro pair
  change iteratedFDeriv ℝ 2 function point
      ![spatialDirection pair.1, spatialDirection pair.2] =
    partialD pair.1 (partialD pair.2 function) point
  have hdirections : (fun index : Fin 2 => spatialDirection (![pair.1, pair.2] index)) =
      ![spatialDirection pair.1, spatialDirection pair.2] := by
    funext index
    fin_cases index <;> rfl
  have hpartial := iteratedFDeriv_two_partial hsmooth ![pair.1, pair.2]
  rw [hdirections] at hpartial
  change iteratedFDeriv ℝ 2 function point
      ![spatialDirection pair.1, spatialDirection pair.2] =
    partialD pair.1 (partialD pair.2 function) point at hpartial
  exact hpartial

theorem exists_frobeniusHessian_derivative_bound :
    ∃ constant : ℝ≥0, 0 < constant ∧
      ∀ (function : SpatialPoint → ℝ) (point : SpatialPoint),
        ContDiffAt ℝ 2 function point →
          ‖iteratedFDeriv ℝ 2 function point‖ ≤ (constant : ℝ) * ‖frobeniusHessian function point‖ := by
  let forget : (SpatialPoint [×2]→L[ℝ] ℝ) →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => SpatialPoint) ℝ :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  let : FiniteDimensional ℝ (SpatialPoint [×2]→L[ℝ] ℝ) :=
    Module.Finite.of_injective forget ContinuousMultilinearMap.toMultilinearMap_injective
  obtain ⟨constant, hconstant, hbound⟩ :=
    hessianEntryCoordinates.toLinearMap.injective_iff_antilipschitz.mp
      hessianEntryCoordinates_injective
  refine ⟨constant, hconstant, ?_⟩
  intro function point hsmooth
  have h := hessianEntryCoordinates.bound_of_antilipschitz hbound (iteratedFDeriv ℝ 2 function point)
  rwa [hessianEntryCoordinates_iteratedFDeriv hsmooth] at h

end

end JSPPenrose.CompactFlatHessian
