module

public import JSPPenrose.ConormalDriftIntegral
public import JSPPenrose.ConormalBoundaryLoadIntegral

/-! The completed mixed equation retains its bulk drift and original surface load. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open NeumannReflection ManifoldMixedGraph EllipticPdes.Sobolev EllipticPdes.Embedding
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance conormalDriftEquationMeasurableSpace : MeasurableSpace M := borel M
local instance conormalDriftEquationBorelSpace : BorelSpace M := ⟨rfl⟩

theorem continuous_conormal_drift_equation_of_intrinsic
    (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hopen : IsOpen domain) (hcompact : IsCompact (closure domain))
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    {radius : ℝ} (hradius : 0 < radius) (hpatch : radius < patch.radius)
    (hinside : ∀ point ∈ closedBall patch.base radius ∩ range (𝓡∂ 3),
      patch.coordinates.parametrization point ∈ domain)
    (hmatrix : ∀ row column, ContinuousOn
      (fun point => patch.principalMatrix data coefficient.tensor coefficient.weight point row column)
      (closedBall patch.base radius ∩ NeumannReflection.closedUpperHalfSpace 0))
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall 0 patch.base radius))
    (hpartial : ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
      (localGraph (generator : IntrinsicH1 data domain hcompact) direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
          partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘
            patch.coordinates.parametrization))
    (source : M → ℝ) (hsource : ContinuousOn source domain) (field : SpatialVectorField M)
    (hfield : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point)
    (load : M → ℝ) (solution : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : EnergyGenerator data domain hcompact,
      coefficient.form hcompact solution test =
        -(∫ point in domain, source point *
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
        (∫ point in domain, data.metric.inner point (field point)
          (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
        (∫ point in (𝓡∂ 3).boundary M,
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point * load point
            ∂data.surfaceAreaMeasure)) :
    MemLp (patch.weightedSource data source) 2
      (volume.restrict (openUpperHalfBall 0 patch.base radius)) ∧
    ∀ test : SpatialPoint → ℝ, IsTest (ball patch.base radius) test →
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in openUpperHalfBall 0 patch.base radius,
          patch.weightedPrincipal data coefficient.tensor coefficient.weight point row column *
            localGraph solution row.succ point * partialD column test point) +
      (∫ point in openUpperHalfBall 0 patch.base radius,
        inner ℝ (patch.weightedDrift data field point) (gradient test point)) =
      -(∫ point in openUpperHalfBall 0 patch.base radius,
        patch.weightedSource data source point * test point) -
      (∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          patch.weightedBoundaryLoad data load
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) := by
  refine ⟨patch.continuous_weightedSource_memLp data hcompact source hsource hpatch hinside, ?_⟩
  intro test htest
  have htestDomain : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain := by
    rintro _ ⟨point, hp, rfl⟩
    exact hinside point ⟨ball_subset_closedBall (htest.2.2 hp.1), hp.2⟩
  let generator : EnergyGenerator data domain hcompact :=
    patch.boundaryTestGenerator test htest.1 htest.2.1
      (htest.2.2.trans (ball_subset_ball hpatch.le)) htestDomain
  have hform := patch.continuousWeightedForm_boundaryTest data endChart hcompact coefficient
    hradius hpatch hmatrix localGraph hpartial test htest.1 htest.2.1 htest.2.2 htestDomain solution
  have hsourceIntegral := patch.continuous_integral_source_boundaryTest data endChart hopen
    source hsource hpatch.le test htest.1 htest.2.1 htest.2.2 htestDomain
  have hdriftIntegral := patch.integral_drift_boundaryTest data endChart field hfield hpatch.le
    test htest.1 htest.2.1 htest.2.2 htestDomain
  have hloadIntegral := patch.integral_load_boundaryTest data load test htest.2.1
    (htest.2.2.trans (ball_subset_ball hpatch.le))
  have heq := hequation generator
  change coefficient.form hcompact solution generator =
    -(∫ point in domain, source point * patch.boundaryTestLift test point ∂data.volume) -
    (∫ point in domain, data.metric.inner point (field point)
      (data.gradient (patch.boundaryTestLift test) point) ∂data.volume) -
    (∫ point in (𝓡∂ 3).boundary M, patch.boundaryTestLift test point * load point
      ∂data.surfaceAreaMeasure) at heq
  rw [hsourceIntegral, hdriftIntegral, hloadIntegral] at heq
  have hprincipal := hform.symm
  simp only [weightedPrincipal, Matrix.smul_apply, smul_eq_mul] at hprincipal ⊢
  rw [hprincipal]
  linarith only [heq]

end

end JSPPenrose.ConormalBoundaryPatch
