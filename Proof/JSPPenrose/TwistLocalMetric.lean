import JSPPenrose.TwistClosed

/-! The pullback of the covariant derivative through a local isometry of initial metrics. -/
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

abbrev FieldAt (V : SpatialVectorField X) (x : X) : Prop :=
  ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun y => TotalSpace.mk' SpatialPoint y (V y)) x

structure LocalMetric (g : SmoothInitialData M) (d : SmoothInitialData X) (i : M → X) : Prop where
  smooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ i
  metric : ∀ y (v w : SpatialTangent y), g.metric.inner y v w =
    d.metric.inner (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y w)

namespace LocalMetric
variable (H : LocalMetric g d i)

def pull (i : M → X) (V : SpatialVectorField X) :=
  VectorField.mpullback (𝓡∂ 3) (𝓡∂ 3) i V

include H

lemma invertible (y : M) : (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y).IsInvertible := by
  let L : SpatialPoint →L[ℝ] SpatialPoint := mfderiv (𝓡∂ 3) (𝓡∂ 3) i y
  have h : Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    have h0 := g.metric.pos y v hn
    rw [H.metric,hv,map_zero] at h0
    exact lt_irrefl _ h0
  have hs := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp h
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

lemma push_pull (V : SpatialVectorField X) (y : M) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) i y (pull i V y) = V (i y) :=
  (H.invertible y).self_apply_inverse _

lemma reg (hv : FieldAt V (i y)) : FieldAt (pull i V) y :=
  hv.mpullback_vectorField_preimage (H.smooth y) (H.invertible y) (by simp)

lemma bracket (hv : FieldAt V (i y)) (hw : FieldAt W (i y)) :
    VectorField.mlieBracket (𝓡∂ 3) (pull i V) (pull i W) y =
      pull i (VectorField.mlieBracket (𝓡∂ 3) V W) y := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 X)
  exact (VectorField.mpullback_mlieBracket (I := 𝓡∂ 3) (I' := 𝓡∂ 3)
    (f := i) (V := V) (W := W) (hv.mdifferentiableAt (by simp))
      (hw.mdifferentiableAt (by simp)) (H.smooth y) (by simp)).symm

omit H in
def defect (g : SmoothInitialData M) (d : SmoothInitialData X) (i : M → X)
    (y : M) (U V W : SpatialVectorField X) : ℝ :=
  g.metric.inner y (g.connection (pull i V) y (pull i U y)) (pull i W y) -
    d.metric.inner (i y) (d.connection V (i y) (U (i y))) (W (i y))

lemma swap (hu : FieldAt U (i y)) (hv : FieldAt V (i y)) (W : SpatialVectorField X) :
    defect g d i y U V W = defect g d i y V U W := by
  have h1 := g.connection_torsion_free ((H.reg hu).mdifferentiableAt (by simp))
    ((H.reg hv).mdifferentiableAt (by simp))
  have h2 := d.connection_torsion_free (hu.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by simp))
  rw [H.bracket hu hv] at h1
  have he := H.metric y (g.connection (pull i V) y (pull i U y) -
      g.connection (pull i U) y (pull i V y)) (pull i W y)
  conv_rhs at he => rw [h1,H.push_pull,H.push_pull,← h2]
  rw [map_sub (g.metric.inner _),sub_apply,map_sub (d.metric.inner _),sub_apply] at he
  unfold defect
  linarith only [he]

end LocalMetric
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
