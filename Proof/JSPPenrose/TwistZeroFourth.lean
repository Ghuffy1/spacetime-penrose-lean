import JSPPenrose.TwistZeroControl
import JSPPenrose.TwistFourth
import JSPPenrose.TwistDualFrame

/-! Fourth order contact of the shift norm square and the normal derivative of the current. -/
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

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph
variable (H : Equations R) (L : Patch.SignedSurface Y R n σ m)

def qLinear (R : Potentials d) (x : X) : SpatialTangent x →ₗ[ℝ] SpatialTangent x where
  toFun := q R x
  map_add' a b := by
    simp only [q,map_add,add_smul,smul_add]
    abel
  map_smul' c a := by
    simp only [q,map_smul,smul_eq_mul,mul_smul,smul_sub,RingHom.id_apply]
    rw [smul_comm (R.u x) c]


variable (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
  (hm : 0 < m) (h0 : ∀ᶠ z in 𝓝 p, R.u (Y.map z) = 0)

include L cover hm h0

include H

theorem both_fourth : Fourth (pair d R.Y R.Y) R.u (Y.map p) ∧
    Fourth (fun x => δ R.N x (current R x)) R.u (Y.map p) := by
  obtain ⟨B,Z,hb,he⟩ := local_expansion d R.Y (Y.map p)
  have hz (i : SpatialIndex) := shift_control H L cover hm h0 ((hb i).mono fun _ h => h.2)
  have hy (i : SpatialIndex) := shift_control H L cover hm h0 ((hb i).mono fun _ h => h.1)
  have hf (i : SpatialIndex) := flux_control L cover hm h0 ((hb i).mono fun _ h => h.1)
  constructor
  · refine (Fourth.sum fun i => (hz i).fourth (hy i)).congr ?_
    filter_upwards [he] with y hy'
    change d.metric.inner y (R.Y y) (R.Y y) =
      ∑ i, pair d R.Y (Z i) y * d.metric.inner y (R.Y y) (B i y)
    exact (congrArg (d.metric.inner y (R.Y y)) hy').trans (by
      simp only [map_sum,map_smul,smul_eq_mul])
  · refine (Fourth.sum fun i => (hz i).fourth (hf i)).congr ?_
    filter_upwards [he] with y hy'
    change δ R.N y (qLinear R y (R.Y y)) =
      ∑ i, pair d R.Y (Z i) y * d.metric.inner y (d.gradient R.N y) (qLinear R y (B i y))
    rw [hy']
    simp only [map_sum,map_smul,smul_eq_mul,d.gradient_pairing]

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
