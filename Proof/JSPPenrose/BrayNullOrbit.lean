import JSPPenrose.BrayNullAction

/-! Connectedness gives a single orbit. Arbitrarily large charts prevent
every nonzero translation from being a period. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullAtlas
open Function
local notation "E" => SpatialPoint
local notation "Iₓ" => (𝓡∂ 3)
local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "Lin" => SpatialPoint →L[ℝ] SpatialPoint
variable {e : AsymptoticEnd X} {c b : SmoothCoordinateChart X}
  {α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint}
  {s t r : ℝ} {p q : X} {u v w y z : SpatialPoint}

def Wide (α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint) : Prop :=
  ∀ s > 0, ∃ p : X, Room α p s

namespace Access
variable [T2Space X] [ConnectedSpace X] (H : Access α r)

def orbit (H : Access α r) (p : X) (v : E) := H.act v p

lemma transitive (p q : X) : ∃ v, H.act v p = q := by
  let P := fun p q : X => ∃ v, H.act v p = q
  refine PreconnectedSpace.induction₂' P ?_ ?_ p q
  · intro x
    obtain ⟨c,hc,hx,ht⟩ := H.room x
    filter_upwards [H.local_domain hc hx ht] with y hy
    refine ⟨⟨_,hy⟩,⟨-(c.chart y - c.chart x),?_⟩⟩
    exact (congrArg (H.act _) hy.symm).trans (H.undo _ _)
  · constructor
    rintro x y z ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨v+w,H.add v w x⟩

lemma free (h : Wide α) (he : H.act v p = p) : v = 0 := by
  obtain ⟨q,hq⟩ := h (‖v‖+1) (by positivity)
  have hv : ‖v‖ < ‖v‖ + 1 := lt_add_one _
  obtain ⟨w,rfl⟩ := H.transitive p q
  apply hq.free hv
  rw [← H.act_at hq hv,← H.add,add_comm,H.add,he]

lemma injective (h : Wide α) (p : X) : Injective (H.orbit p) := by
  intro u v he
  change H.act u p = H.act v p at he
  apply sub_eq_zero.mp
  apply H.free h (p:=p)
  rw [sub_eq_add_neg,H.add,he,H.undo]

lemma bijective (h : Wide α) (p : X) : Bijective (H.orbit p) :=
  ⟨H.injective h p,H.transitive p⟩

def equiv (H : Access α r) (h : Wide α) (p : X) : E ≃ X :=
  Equiv.ofBijective _ (H.bijective h p)

lemma equiv_apply (h : Wide α) (p : X) (z : E) : H.equiv h p z = H.act z p := rfl

end Access

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

