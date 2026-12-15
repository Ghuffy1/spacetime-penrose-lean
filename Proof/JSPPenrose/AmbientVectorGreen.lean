module

public import JSPPenrose.AmbientVectorGreenAlgebra
public import JSPPenrose.CompactScalarGreen

/-!
The physical-boundary Green identity for an arbitrary smooth compactly
supported tangent field uses the original metric and inward normal.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance ambientVectorGreenMeasurableSpace : MeasurableSpace M := borel M
local instance ambientVectorGreenBorelSpace : BorelSpace M := ⟨rfl⟩

def boundaryNormalPairing (data : SmoothInitialData M) (field : SpatialVectorField M) (point : M) : ℝ := by
  classical
  exact if hpoint : point ∈ (𝓡∂ 3).boundary M then
    data.metric.inner point (field point) (data.boundaryUnitNormal.value ⟨point, hpoint⟩) else 0

theorem boundaryNormalPairing_of_gradient_representation (data : SmoothInitialData M)
    {index : Type*} [Fintype index] (field : SpatialVectorField M)
    (potential coefficient : index → M → ℝ)
    (hfield : ∀ point, field point = ∑ i, coefficient i point • data.gradient (potential i) point)
    (point : M) :
    -data.boundaryNormalPairing field point =
      ∑ i, coefficient i point * data.originalBoundaryOutwardFluxDensity (potential i) point := by
  classical
  by_cases hpoint : point ∈ (𝓡∂ 3).boundary M
  · simp only [boundaryNormalPairing, originalBoundaryOutwardFluxDensity, dite_eq_left hpoint]
    rw [hfield point]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
      data.gradient_pairing, mul_neg, Finset.sum_neg_distrib]
  · simp only [boundaryNormalPairing, originalBoundaryOutwardFluxDensity, dite_eq_right hpoint,
      mul_zero, Finset.sum_const_zero, neg_zero]

theorem integral_vectorGreenIntegrand_eq_boundary (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (field : SpatialVectorField M) (test : M → ℝ)
    (hfield : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint point (field point)))
    (hsupport : IsCompact (closure {point | field point ≠ 0}))
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test) :
    Integrable (data.vectorGreenIntegrand field test) data.volume ∧
      IntegrableOn (fun point => test point * data.boundaryNormalPairing field point)
        ((𝓡∂ 3).boundary M) data.surfaceAreaMeasure ∧
      (∫ point, data.vectorGreenIntegrand field test point ∂data.volume) =
        -(∫ point in (𝓡∂ 3).boundary M,
          test point * data.boundaryNormalPairing field point ∂data.surfaceAreaMeasure) := by
  classical
  obtain ⟨indices, potential, coefficient, hpotential, hcoefficient, hcompact, hrepresentation⟩ :=
    data.exists_finite_gradient_representation endChart field hfield hsupport
  let tests (i : indices × SpatialIndex) (point : M) := coefficient i point * test point
  have htests (i : indices × SpatialIndex) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (tests i) :=
    (hcoefficient i).mul htest
  have htestsCompact (i : indices × SpatialIndex) : HasCompactSupport (tests i) :=
    (hcompact i).mul_right
  have hgreen (i : indices × SpatialIndex) := data.integral_scalarGreenIntegrand_compact_test
    endChart (potential i) (tests i) (hpotential i) (htests i) (htestsCompact i)
  have hsum : (fun point => ∑ i, data.scalarGreenIntegrand (potential i) (tests i) point) =
      data.vectorGreenIntegrand field test := by
    funext point
    exact (data.vectorGreenIntegrand_of_gradient_representation field potential coefficient test
      hpotential hcoefficient htest hrepresentation point).symm
  have hboundarySum : (fun point => ∑ i,
      tests i point * data.originalBoundaryOutwardFluxDensity (potential i) point) =
        fun point => -(test point * data.boundaryNormalPairing field point) := by
    funext point
    rw [neg_mul_eq_mul_neg, data.boundaryNormalPairing_of_gradient_representation
      field potential coefficient hrepresentation point, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [tests]
    ring
  have hbulk : Integrable (data.vectorGreenIntegrand field test) data.volume := by
    rw [← hsum]
    exact integrable_finsetSum Finset.univ (fun i _ => (hgreen i).1)
  have hboundary : IntegrableOn (fun point => -(test point * data.boundaryNormalPairing field point))
      ((𝓡∂ 3).boundary M) data.surfaceAreaMeasure := by
    rw [← hboundarySum]
    exact integrable_finsetSum Finset.univ (fun i _ => (hgreen i).2.1)
  have hboundaryPositive : IntegrableOn (fun point => test point * data.boundaryNormalPairing field point)
      ((𝓡∂ 3).boundary M) data.surfaceAreaMeasure := by
    change IntegrableOn (-(fun point => test point * data.boundaryNormalPairing field point)) _ _ at hboundary
    simpa only [neg_neg] using hboundary.neg
  refine ⟨hbulk, hboundaryPositive, ?_⟩
  rw [← hsum, integral_finsetSum Finset.univ (fun i _ => (hgreen i).1)]
  simp_rw [fun i => (hgreen i).2.2]
  rw [← integral_finsetSum Finset.univ (fun i _ => (hgreen i).2.1), hboundarySum, integral_neg]

end

end JSPPenrose.SmoothInitialData
