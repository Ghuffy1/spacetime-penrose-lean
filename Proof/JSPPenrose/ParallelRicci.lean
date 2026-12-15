import JSPPenrose.ParallelSkew
import JSPPenrose.ParallelTrace

/-! The Ricci endomorphism is smooth and its trace derivative can be computed in fields parallel at the point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Parallel
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000
open ContinuousLinearMap
variable {ι : Type*} [Fintype ι] {u v : SpatialTangent x} {U Z : SpatialVectorField X}

variable {B : ι → SpatialVectorField X}

variable (H : Frame d x B)

def ric (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  d.ricciValue x (V x) (W x)

def ricOp (d : SmoothInitialData X) : Operator X := fun x =>
  letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  MetricContraction.raiseIndex (d.ricciTensor x)

omit [T2Space X] in
lemma ric_inner (v w : SpatialTangent x) :
    d.metric.inner x (ricOp d x v) w = d.ricciValue x v w := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  exact MetricContraction.raiseIndex_inner (d.ricciTensor x) v w

omit [T2Space X] in
lemma ric_regular (d : SmoothInitialData X) (h : Regular V) (k : Regular W) :
    C∞ (ric d V W) := MetricTest.regular_ricci d h k

lemma ric_smooth (d : SmoothInitialData X) : SmoothOp (ricOp d) := by
  intro V h point
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : X → Type _) :=
    ⟨d.metric.inner, d.metric.contMDiff, fun _ _ _ => rfl⟩
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 X)
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ X)
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : X → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ point
  apply d.section_smooth_of_metric_pairings hframe trivialization.open_baseSet hpoint
  intro index
  let Z := trivialization.localFrame basis
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) point).mem_iff.mp
    (trivialization.open_baseSet.mem_nhds hpoint)
  let W : SpatialVectorField X := (b : X → ℝ) • Z index
  have hw : Regular W := by
    intro y
    by_cases hy : y ∈ tsupport b
    · exact b.contMDiffAt.smul_section (hframe.contMDiffAt trivialization.open_baseSet (hb hy) index)
    apply (contMDiffAt_zeroSection ℝ (SpatialTangent : X → Type _) (x := y)).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hy] with z hz
    simp [W,zeroSection,image_eq_zero_of_notMem_tsupport hz]
  apply (ric_regular d h hw point).congr_of_eventuallyEq
  filter_upwards [b.eventuallyEq_one] with y hy
  change d.metric.inner y (ricOp d y (V y)) (Z index y) =
    d.ricciValue y (V y) (b y • Z index y)
  rw [ric_inner,hy,Pi.one_apply,one_smul]

include H in
lemma scalar_derivative (u : SpatialTangent x) :
    δ d.scalarCurvature x u = ∑ i, δ (ric d (B i) (B i)) x u := by
  have he (i) : pair d (applyField (ricOp d) (B i)) (B i) = ric d (B i) (B i) :=
    funext fun _ => ric_inner _ _
  have ht := derivative H (ric_smooth d) u
  simp only [he] at ht
  exact ht

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
