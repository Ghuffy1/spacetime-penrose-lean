import JSPPenrose.TwistLocalMetric

/-! Metric compatibility and torsion give naturality of the Levi-Civita connection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson
open SmoothInitialData SmoothFlow FiberBundle ContinuousLinearMap

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {y : M} {d : SmoothInitialData X} {g : SmoothInitialData M} {i : M → X}
  {U V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
namespace LocalMetric
variable (H : LocalMetric g d i)

include H

lemma opposite (U : SpatialVectorField X) (hv : FieldAt V (i y)) (hw : FieldAt W (i y)) :
    defect g d i y U V W = -defect g d i y U W V := by
  have h1 := g.connection_metricDerivative_zero (pull i U y)
    ((H.reg hv).mdifferentiableAt (by simp)) ((H.reg hw).mdifferentiableAt (by simp))
  have h2 := d.connection_metricDerivative_zero (U (i y))
    (hv.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at h1 h2
  have ht := tensorEvaluation_mdifferentiableAt
    (d.metric.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))
  have he : (fun x => g.metric.inner x (pull i V x) (pull i W x)) =
      (fun p => d.metric.inner p (V p) (W p)) ∘ i := by
    ext z
    rw [H.metric,H.push_pull,H.push_pull,Function.comp_apply]
  rw [he,mvfderiv_comp_apply y ht ((H.smooth y).mdifferentiableAt (by simp)),
    H.push_pull,g.metric.symm y (pull i V y)] at h1
  rw [d.metric.symm (i y) (V (i y))] at h2
  unfold defect
  linarith only [h1,h2]

lemma flat_defect (hu : FieldAt U (i y)) (hv : FieldAt V (i y)) (hw : FieldAt W (i y)) :
    defect g d i y U V W = 0 := by
  linarith only [H.swap hu hv W,H.swap hw hu V,H.swap hv hw U,
    H.opposite U hv hw,H.opposite V hw hu,H.opposite W hu hv]

lemma connection_pair (hv : FieldAt V (i y)) (v w : SpatialTangent y) :
    g.metric.inner y (g.connection (pull i V) y v) w =
      d.metric.inner (i y)
        (d.connection V (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v))
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y w) := by
  let expand (u : SpatialTangent y) := extend SpatialPoint (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y u)
  have hr (u : SpatialTangent y) : FieldAt (expand u) (i y) :=
    contMDiffAt_extend (𝓡∂ 3) SpatialPoint _ (k := ∞)
  have he (u : SpatialTangent y) : expand u (i y) = mfderiv (𝓡∂ 3) (𝓡∂ 3) i y u :=
    extend_apply_self _ _
  have hh (u : SpatialTangent y) : pull i (expand u) y = u :=
    (H.invertible y).injective ((H.push_pull _ y).trans (he u))
  have h := H.flat_defect (hr v) hv (hr w)
  unfold defect at h
  rwa [hh,hh,he,he,sub_eq_zero] at h

lemma connection (hv : FieldAt V (i y)) (v : SpatialTangent y) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) i y (g.connection (pull i V) y v) =
      d.connection V (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  obtain ⟨z,rfl⟩ := (H.invertible y).surjective w
  have h := H.connection_pair hv v z
  rw [H.metric] at h
  exact h

end LocalMetric
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
