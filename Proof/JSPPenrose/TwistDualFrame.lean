import JSPPenrose.TwistRegularAt

/-! Local decomposition into sums of metric pairings against a smooth dual frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


theorem local_expansion (d : SmoothInitialData X) (V : SpatialVectorField X) (x : X) :
    ∃ B Z : SpatialIndex → SpatialVectorField X,
      (∀ i, ∀ᶠ y in 𝓝 x, SmoothFieldAt (B i) y ∧ SmoothFieldAt (Z i) y) ∧
        ∀ᶠ y in 𝓝 x, V y = ∑ i, pair d V (Z i) y • B i y := by
  classical
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : X → Type _) :=
    ⟨d.metric.inner, d.metric.contMDiff, fun _ _ _ => rfl⟩
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 X)
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ X)
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : X → Type _) x
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : x ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ x

  let B := trivialization.localFrame basis
  let coeff := trivialization.localFrameCoeff (𝓡∂ 3) basis
  let Z (i : SpatialIndex) : SpatialVectorField X := fun y =>
    (InnerProductSpace.toDual ℝ (SpatialTangent y)).symm (coeff i y).toContinuousLinearMap
  have he (i : SpatialIndex) (y : X) (v : SpatialTangent y) :
      d.metric.inner y (Z i y) v = coeff i y v := by
    change inner ℝ (Z i y) v = (coeff i y).toContinuousLinearMap v
    unfold Z
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨B,Z,fun i => ?_,?_⟩
  · filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with y hy
    refine ⟨hframe.contMDiffAt trivialization.open_baseSet hy i,?_⟩
    apply d.section_smooth_of_metric_pairings hframe trivialization.open_baseSet hy
    intro j
    simp only [he]
    exact contMDiffAt_localFrameCoeff basis hy
      (hframe.contMDiffAt trivialization.open_baseSet hy j) i
  · simp only [pair,d.metric.symm _ (V _),he]
    exact trivialization.eventually_eq_localFrame_sum_coeff_smul basis hpoint

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
