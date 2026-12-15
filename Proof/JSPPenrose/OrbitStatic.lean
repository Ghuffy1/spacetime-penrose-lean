import JSPPenrose.OrbitRicciShift

/-! The full static vacuum equation on the timelike region. -/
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


variable (H : Timelike R)
include H


lemma trace_product (hv : FieldAt V x) (hw : FieldAt W x) :
    tr (((metric H).connection W x).comp ((metric H).connection V x)) =
      tr ((d.connection W x).comp (d.connection V x)) +
      tr ((D R x (V x)).comp (d.connection W x)) +
      tr ((D R x (W x)).comp (d.connection V x)) +
      tr ((D R x (W x)).comp (D R x (V x))) := by
  rw [connection_map H hw,connection_map H hv]
  simp only [add_comp,comp_add,trace_add]
  rw [trace_flip (d.connection W x) (D R x (V x))]
  ring

variable [T2Space X]

lemma static_fields (hx : x ∈ (𝓡∂ 3).interior X)
    (hv : FieldAt V x) (hw : ∀ᶠ y in 𝓝 x, FieldAt W y) :
    (metric H).hessianTensor (L R) x (W x) (V x) / L R x =
      (metric H).ricciValue x (W x) (V x) := by
  have hz := hw.self_of_nhds
  have he : weighted (metric H) (L R) W =ᶠ[𝓝 x] weighted d R.u W :=
    hw.mono fun _ h => div_equal H h
  have he' : δ (weighted (metric H) (L R) W) x = δ (weighted d R.u W) x := he.mfderiv_eq
  have h := weighted_exchange (L_reg H) (L_pos H) (metric H) hx hv hz
  rw [he',weighted_exchange R.lapse H.positive d hx hv hz,shifted_div H hv hw,
    div_field H hv hz,trace_product H hv hz,orbit_rate H,orbit_rate H] at h
  have hr : rate R.u = c R := rfl
  rw [hr] at h
  linarith only [h,cancel H (V x) (W x)]

theorem static (hx : x ∈ (𝓡∂ 3).interior X) (v w : SpatialTangent x) :
    (metric H).hessianTensor (L R) x v w =
      L R x * (metric H).ricciValue x v w := by
  obtain ⟨W,rfl,hw⟩ := nearby_field v
  obtain ⟨V,rfl,hv⟩ := nearby_field w
  rw [mul_comm]
  exact (div_eq_iff (L_pos H x).ne').mp (static_fields H hx hv.self_of_nhds hw)

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
