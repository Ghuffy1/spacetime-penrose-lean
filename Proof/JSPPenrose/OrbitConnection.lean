import JSPPenrose.OrbitDifference

/-! Metric compatibility and torsion determine the orbit Levi-Civita connection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Orbit
open Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


variable {U : SpatialVectorField X} (H : Timelike R)

def error (H : Timelike R) (x : X) (U V W : SpatialVectorField X) : ℝ :=
  (metric H).metric.inner x ((metric H).connection V x (U x)) (W x) -
    (metric H).metric.inner x (d.connection V x (U x) + D R x (U x) (V x)) (W x)

include H

lemma symmetric (hu : FieldAt U x) (hv : FieldAt V x) (W : SpatialVectorField X) :
    error H x U V W = error H x V U W := by
  have h1 := (metric H).connection_torsion_free (hu.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by simp))
  have h2 := d.connection_torsion_free (hu.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by simp))
  have he := congrArg (fun z => (metric H).metric.inner x z (W x)) (h1.trans h2.symm)
  simp only [map_sub,sub_apply] at he
  simp only [error,map_add,add_apply,D_symm R (V x) (U x)]
  linarith only [he]

lemma compatible (hv : FieldAt V x) (hw : FieldAt W x) (v : SpatialTangent x) :
    δ (pair (metric H) V W) x v =
    (metric H).metric.inner x (d.connection V x v + D R x v (V x)) (W x) +
    (metric H).metric.inner x (d.connection W x v + D R x v (W x)) (V x) := by
  have he : pair (metric H) V W = pair d V W + B R V W :=
    funext fun y => orbit_pair H _ _
  rw [he,mvfderiv_add ((pair_local d hv hw).mdifferentiableAt (by simp))
    ((B_reg H hv hw).mdifferentiableAt (by simp)),add_apply,
    B_derivative H hv hw,derivative_local hv hw,d.metric.symm _ (V x)]
  simp only [map_add,add_apply,D_pair H]
  simp only [orbit_pair H,scaled_pair H,dual H,
    f,add_apply,smul_apply,smul_eq_mul]
  ring

lemma opposite (U : SpatialVectorField X) (hv : FieldAt V x) (hw : FieldAt W x) :
    error H x U V W = -error H x U W V := by
  have h := compatible H hv hw (U x)
  rw [derivative_local hv hw,(metric H).metric.symm _ (V x)] at h
  unfold error
  linarith only [h]

lemma error_zero (hu : FieldAt U x) (hv : FieldAt V x) (hw : FieldAt W x) :
    error H x U V W = 0 := by
  linarith only [symmetric H hu hv W,symmetric H hw hu V,symmetric H hv hw U,
    opposite H U hv hw,opposite H V hw hu,opposite H W hu hv]

lemma connection (hw : FieldAt W x) (v : SpatialTangent x) :
    (metric H).connection W x v = d.connection W x v + D R x v (W x) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨(metric H).metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  have hr (u : SpatialTangent x) : FieldAt (extend SpatialPoint u) x :=
    contMDiffAt_extend (𝓡∂ 3) SpatialPoint _ (k := ∞)
  have he := error_zero H (hr v) hw (hr w)
  unfold error at he
  rw [extend_apply_self,extend_apply_self,sub_eq_zero] at he
  exact he

lemma connection_map (hw : FieldAt W x) :
    (metric H).connection W x = d.connection W x + D R x (W x) := by
  ext v
  rw [connection H hw,D_symm R,add_apply]

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
