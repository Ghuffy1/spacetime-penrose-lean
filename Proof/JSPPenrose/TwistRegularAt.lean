import JSPPenrose.TwistPositiveLapse

/-! Local regularity for the twist and the differential of a metric pairing. -/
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


def SmoothFieldAt (V : SpatialVectorField X) (x : X) :=
  ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
    (fun z => TotalSpace.mk' SpatialPoint z (V z)) x

lemma pair_local (d : SmoothInitialData X) (h : SmoothFieldAt V x) (hw : SmoothFieldAt W x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (pair d V W) x :=
  tensorEvaluation_smoothAt d.metric.contMDiff.contMDiffAt h hw

lemma derivative_local (h : SmoothFieldAt V x) (hw : SmoothFieldAt W x) (v : SpatialTangent x) :
    δ (pair d V W) x v =
      d.metric.inner x (d.connection V x v) (W x) +
      d.metric.inner x (V x) (d.connection W x v) := by
  unfold SmoothFieldAt at h hw
  have he := d.connection_metricDerivative_zero v
    (h.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at he
  unfold pair
  linarith only [he]

lemma flat_pair_local (d : SmoothInitialData X) (hv : SmoothFieldAt V x) (hw : SmoothFieldAt W x)
    (h0 : V x = 0) (h1 : W x = 0) : FlatJet (pair d V W) x := by
  refine ⟨by simp [pair,h0],?_⟩
  ext v
  rw [derivative_local hv hw,h1,h0,map_zero,map_zero,zero_apply,zero_apply,add_zero]

lemma raised_local (d : SmoothInitialData X) (h : SmoothFieldAt V x) :
    SmoothFieldAt (raised d V) x := by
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
  apply d.section_smooth_of_metric_pairings hframe trivialization.open_baseSet hpoint
  intro index
  simp only [raised,shape_pair]
  exact tensorEvaluation_smoothAt d.tensor_smooth.contMDiffAt h
    (hframe.contMDiffAt trivialization.open_baseSet hpoint index)

lemma flux_local (R : Potentials d) (h : SmoothFieldAt V x) : SmoothFieldAt (flux R V) x := by
  have ha : SmoothFieldAt (angular R V) x :=
    (d.connection_apply_smooth h (R.shift x)).add_section ((R.lapse x).smul_section (raised_local d h))
  exact (((pair_local d (electric_reg R x) h).smul_section (R.shift x)).sub_section
    ((pair_local d (R.shift x) h).smul_section (electric_reg R x))).sub_section
      ((R.lapse x).smul_section ha)

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
