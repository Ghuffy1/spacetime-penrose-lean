import JSPPenrose.BrayNullTravel

/-! The local addition law holds as long as the endpoints are in the chart. -/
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

variable [T2Space X]

lemma Room.step_zero (h : Room α p r) (hr : 0 < r) : step α 0 p = p := by
  obtain ⟨c,hc,hp,ht⟩ := h
  rw [step_eq hc hp ht (show ‖(0:E)‖ < r by simpa using hr),travel,add_zero,c.chart.left_inv hp]

lemma Room.free (h : Room α p r) (hv : ‖v‖ < r) (hf : step α v p = p) : v = 0 := by
  obtain ⟨c,hc,hp,ht⟩ := h
  have hh := congrArg c.chart hf
  have hz : c.chart p + v ∈ ball (c.chart p) r := by
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_left]
  rw [step_eq hc hp ht hv,travel,c.chart.right_inv (ht hz)] at hh
  exact add_left_cancel (hh.trans (add_zero _).symm)

lemma Room.step_add (h : Room α p r) (hv : ‖v‖ < r) (hw : ‖v+w‖ < r) :
    step α w (step α v p) = step α (v+w) p := by
  obtain ⟨c,hc,hp,ht⟩ := h
  have hz : c.chart p + v ∈ ball (c.chart p) r := by
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_left]
  have hy : c.chart p + (v+w) ∈ ball (c.chart p) r := by
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_left]
  have he : c.chart (travel c p v) = c.chart p + v := c.chart.right_inv (ht hz)
  have ha := between hc (p:=travel c p v) (v:=w) (c.chart.map_target (ht hz)) ht
    (by rwa [he]) (by rwa [he,add_assoc])
  rw [step_eq hc hp ht hv,step_eq hc hp ht hw,ha.value]
  change c.chart.symm (c.chart (travel c p v) + w) = c.chart.symm (c.chart p + (v+w))
  rw [he,add_assoc]

lemma Room.iterate (h : Room α p r) (n : ℕ) (hv : ‖n • v‖ < r) :
    (step α v)^[n] p = step α (n • v) p := by
  induction n with
  | zero =>
    rw [zero_smul] at hv ⊢
    rw [norm_zero] at hv
    exact (h.step_zero hv).symm
  | succ n ih =>
    have hh : ‖n • v‖ < r := by
      have hn (k : ℕ) : ‖k • v‖ = (k:ℝ) * ‖v‖ := by
        rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ k)]
      rw [hn] at hv ⊢
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ n) (norm_nonneg _)) hv
    rw [iterate_succ_apply',ih hh,add_smul,one_smul]
    apply h.step_add hh
    rwa [add_smul,one_smul] at hv

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

