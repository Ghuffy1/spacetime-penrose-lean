import JSPPenrose.BrayNullPrimitive
import JSPPenrose.DevelopCover

/-! A primitive chart with a quantitative inverse radius. -/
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

def Room (α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint) (p : X) (r : ℝ) : Prop :=
  ∃ c : SmoothCoordinateChart X, Adapted α c ∧ p ∈ c.chart.source ∧ ball (c.chart p) r ⊆ c.chart.target

def slope (A : E ≃L[ℝ] E) : ℝ := ‖(A.symm : Lin)‖⁻¹ / 2

lemma slope_pos (A : E ≃L[ℝ] E) : 0 < slope A := half_pos (inv_pos.mpr A.symm.norm_pos)

lemma Room.mono (h : Room α p s) (hr : r ≤ s) : Room α p r := by
  obtain ⟨c,hc,hp,hs⟩ := h
  exact ⟨c,hc,hp,(ball_subset_ball hr).trans hs⟩

variable (H : Closed e α)
include H

lemma quantitative (hp : p ∈ c.chart.source) (hs : 0 < s)
    (A : E ≃L[ℝ] E)
    (ht : ball (c.chart p) (2*s) ⊆ c.chart.target)
    (ha : ∀ z ∈ ball (c.chart p) (2*s), ‖inChart α c z - (A : Lin)‖ ≤ slope A) :
    Room α p (slope A * s) := by
  let y := c.chart p
  let U := ball y (2*s)
  have h₀ : y ∈ U := mem_ball_self (by positivity)
  have ho : IsOpen U := isOpen_ball
  have hc : Convex ℝ U := convex_ball _ _
  obtain ⟨f,hf⟩ := primitive H ho hc ht
  let a : ℝ≥0 := ⟨slope A,(slope_pos A).le⟩
  have hlin : ApproximatesLinearOn f (A : Lin) U a := by
    intro x hx z hz
    apply hc.norm_image_sub_le_of_norm_fderiv_le' (fun w hw => (hf w hw).differentiableAt) _ hz hx
    intro w hw
    rw [(hf w hw).fderiv]
    exact ha w hw
  have hslope : (↑(‖(A.symm : Lin)‖₊⁻¹) : ℝ) = 2 * slope A := by
    rw [NNReal.coe_inv,coe_nnNorm,slope]
    ring
  have hlt : Subsingleton E ∨ a < ‖(A.symm : Lin)‖₊⁻¹ := by
    right
    rw [← NNReal.coe_lt_coe,hslope]
    change slope A < 2 * slope A
    linarith only [slope_pos A]
  let L := hlin.toOpenPartialHomeomorph f U hlt ho
  have hb := hlin.closedBall_subset_target hlt ho hs.le
    (show closedBall y s ⊆ U from closedBall_subset_ball (by linarith only [hs]))
  rw [hslope,show 2*slope A - (a:ℝ) = slope A by change 2*slope A - slope A = _; ring] at hb
  obtain ⟨b,he,hb'⟩ := NullAtlas.change H (L:=L) ht hf
  refine ⟨b,hb',?_,?_⟩
  · rw [he]
    exact ⟨hp,h₀⟩
  rw [he]
  intro z hz
  have hz' : z ∈ L.target := hb (ball_subset_closedBall hz)
  exact ⟨hz',ht (L.map_target hz')⟩

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

