import JSPPenrose.OrbitPullTrace

/-! The Ricci tensor of a pulled back metric, via divergence exchange with local test fields. -/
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

open Twist
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "φ" => mfderiv (𝓡∂ 3) (𝓡∂ 3) i

include H


lemma divergence_transport (hv : FieldAt V (i y)) (hw : ∀ᶠ z in 𝓝 (i y), FieldAt W z) :
    g.vectorDivergence (g.covariantDerivative (pull i V) (pull i W)) y =
      d.vectorDivergence (d.covariantDerivative V W) (i y) := by
  have hz := hw.self_of_nhds
  have ha : FieldAt (d.covariantDerivative V W) (i y) := d.connection_apply_smooth hv hz
  have hb : FieldAt (g.covariantDerivative (pull i V) (pull i W)) y :=
    g.connection_apply_smooth (H.reg hv) (H.reg hz)
  have he : g.covariantDerivative (pull i V) (pull i W) =ᶠ[𝓝 y]
      pull i (d.covariantDerivative V W) := by
    filter_upwards [(H.smooth.continuous.tendsto y).eventually hw] with z h
    exact H.transport V h
  have hh := g.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hb.mdifferentiableAt (by simp)) ((H.reg ha).mdifferentiableAt (by simp)) (by simp) he
  rw [← H.divergence ha]
  unfold vectorDivergence
  rw [hh]

variable [T2Space X]

lemma divergence_diff (hw : ∀ᶠ z in 𝓝 (i y), FieldAt W z) (v : SpatialTangent y) :
    δ (g.vectorDivergence (pull i W)) y v =
      δ (d.vectorDivergence W) (i y) (φ y v) := by
  have he : g.vectorDivergence (pull i W) =ᶠ[𝓝 y] d.vectorDivergence W ∘ i := by
    filter_upwards [(H.smooth.continuous.tendsto y).eventually hw] with z h
    exact H.divergence h
  have hs : δ (g.vectorDivergence (pull i W)) y = δ (d.vectorDivergence W ∘ i) y :=
    he.mfderiv_eq
  rw [hs,mvfderiv_comp_apply y ((d.vectorDivergence_smoothAt hw.self_of_nhds).mdifferentiableAt
    (by simp)) ((H.smooth y).mdifferentiableAt (by simp))]

lemma ricci (v w : SpatialTangent y) : g.ricciValue y v w =
    d.ricciValue (i y) (φ y v) (φ y w) := by
  obtain ⟨W,he,hw⟩ := Orbit.nearby_field (φ y v)
  obtain ⟨V,ha,hv⟩ := Orbit.nearby_field (φ y w)
  have hb : pull i W y = v := (H.invertible y).injective ((H.push_pull W y).trans he)
  have hc : pull i V y = w := (H.invertible y).injective ((H.push_pull V y).trans ha)
  have ht := H.divergence_diff hw (pull i V y)
  rw [H.push_pull,divergence_exchange g (H.reg hv.self_of_nhds) (H.reg hw.self_of_nhds),
    divergence_exchange d hv.self_of_nhds hw.self_of_nhds] at ht
  have hp := H.product hv.self_of_nhds hw.self_of_nhds
  unfold tr at hp
  rw [H.divergence_transport hv.self_of_nhds hw,hp,hb,hc,he,ha] at ht
  linarith only [ht]

end LocalMetric
end Robinson
end JSPPenrose.FixedProfileJet.ExhaustionData
