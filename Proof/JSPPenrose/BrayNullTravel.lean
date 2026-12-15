import JSPPenrose.BrayNullLift
import JSPPenrose.BrayNullRadius

/-! Straight travel in any one chart is independent of the chosen chart. -/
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

def Reaches (α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint) (p : X) (v : E) (q : X) :=
  ∃ c : SmoothCoordinateChart X, Adapted α c ∧ p ∈ c.chart.source ∧ travel c p v = q ∧
    ∃ (y : E) (s : ℝ), (0:E) ∈ ball y s ∧ v ∈ ball y s ∧
      ∀ z ∈ ball y s, c.chart p + z ∈ c.chart.target

def step (α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint) (v : E) (p : X) : X := by
  classical
  exact if h : ∃ q, Reaches α p v q then h.choose else p

lemma center (v y z : E) (s : ℝ) :
    v ∈ ball (z-y) s ↔ y+v ∈ ball z s := by
  rw [mem_ball,mem_ball,dist_eq_norm,dist_eq_norm,show v - (z-y) = y+v-z by abel]

lemma between (hc : Adapted α c) (hp : p ∈ c.chart.source)
    (ht : ball y s ⊆ c.chart.target) (h₀ : c.chart p ∈ ball y s)
    (h₁ : c.chart p + v ∈ ball y s) : Reaches α p v (travel c p v) := by
  refine ⟨c,hc,hp,rfl,y-c.chart p,s,?_,(center _ _ _ _).mpr h₁,?_⟩
  · rw [center,add_zero]
    exact h₀
  exact fun _ hz => ht ((center _ _ _ _).mp hz)

variable [T2Space X]

lemma Reaches.unique {q' : X} (h : Reaches α p v q) (k : Reaches α p v q') : q = q' := by
  obtain ⟨c,hc,hp,rfl,y,s,h₀,h₁,h₂⟩ := h
  obtain ⟨b,hb,hp',rfl,z,t,k₀,k₁,k₂⟩ := k
  refine NullAtlas.unique hc (isOpen_ball.inter isOpen_ball)
    (((convex_ball y s).inter (convex_ball z t)).isPreconnected)
    (f:=travel c p) (g:=travel b p)
    (fun u hu => ⟨hc.lift (h₂ u hu.1),c.chart.map_target (h₂ u hu.1)⟩)
    (fun u hu => hb.lift (k₂ u hu.2)) ⟨h₀,k₀⟩ ?_ ⟨h₁,k₁⟩
  rw [travel,travel,add_zero,add_zero,c.chart.left_inv hp,b.chart.left_inv hp']

lemma Reaches.value (h : Reaches α p v q) : step α v p = q := by
  classical
  have hh : ∃ z, Reaches α p v z := ⟨q,h⟩
  rw [step,dite_eq_left hh]
  exact Reaches.unique hh.choose_spec h

lemma step_eq (hc : Adapted α c) (hp : p ∈ c.chart.source)
    (ht : ball (c.chart p) s ⊆ c.chart.target) (hv : ‖v‖ < s) :
    step α v p = travel c p v :=
  (between hc hp ht (mem_ball_self (lt_of_le_of_lt (norm_nonneg _) hv))
    (by rwa [mem_ball,dist_eq_norm,add_sub_cancel_left])).value

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

