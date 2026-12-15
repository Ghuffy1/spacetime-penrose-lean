import JSPPenrose.BrayNullSubdivision

/-! The resulting global translations form an action of the additive vector space. -/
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

lemma common (hr : 0 < r) (v w : E) :
    ∃ n, Fine r n v ∧ Fine r n w ∧ Fine r n (v+w) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((‖v‖+‖w‖) / r)
  have hp := (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hr.le).trans_lt hn
  have h (z : E) (hz : ‖z‖ ≤ ‖v‖ + ‖w‖) : Fine r n z := by
    refine ⟨by exact_mod_cast hp,?_⟩
    rw [stride,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_eq_div,
      div_lt_iff₀ hp,mul_comm]
    exact hz.trans_lt ((div_lt_iff₀ hr).mp hn)
  exact ⟨n,h v (le_add_of_nonneg_right (norm_nonneg _)),
    h w (le_add_of_nonneg_left (norm_nonneg _)),h _ (norm_add_le _ _)⟩

namespace Access
variable [T2Space X] (H : Access α r)

lemma zero (p : X) : H.act 0 p = p := by
  rw [H.act_at (H.room p) (show ‖(0:E)‖ < r by simpa using H.positive)]
  exact (H.room p).step_zero H.positive

lemma add (v w : E) (p : X) : H.act (v+w) p = H.act w (H.act v p) := by
  obtain ⟨n,hv,hw,hs⟩ := common H.positive v w
  have h₀ : stride n v + stride n w = stride n (v+w) := (smul_add _ _ _).symm
  have h₁ : stride n w + stride n v = stride n (v+w) := (add_comm _ _).trans h₀
  have hh (x : X) := (H.room x).step_add hv.2
    (show ‖stride n v + stride n w‖ < r by rw [h₀]; exact hs.2)
  have hk (x : X) := (H.room x).step_add hw.2
    (show ‖stride n w + stride n v‖ < r by rw [h₁]; exact hs.2)
  have hc : Function.Commute (step α (stride n w)) (step α (stride n v)) := by
    intro x
    rw [hh,hk,h₀,h₁]
  have he : step α (stride n (v+w)) = step α (stride n w) ∘ step α (stride n v) := by
    funext x
    rw [Function.comp_apply,hh,h₀]
  rw [H.act_eq hs,H.act_eq hw,H.act_eq hv,path,path,path,he,hc.comp_iterate]
  rfl

lemma undo (v : E) (p : X) : H.act (-v) (H.act v p) = p := by
  rw [← H.add,add_neg_cancel,H.zero]

lemma local_action (hc : Adapted α c) (hp : p ∈ c.chart.source)
    (ht : ball (c.chart p) s ⊆ c.chart.target) (hv : ‖v‖ < s) :
    H.act v p = travel c p v := by
  rw [H.act_at (show Room α p s from ⟨c,hc,hp,ht⟩) hv,step_eq hc hp ht hv]

lemma local_domain (hc : Adapted α c) (hp : p ∈ c.chart.source)
    (ht : ball (c.chart p) r ⊆ c.chart.target) :
    ∀ᶠ q in 𝓝 p, H.act (c.chart q - c.chart p) p = q := by
  filter_upwards [c.chart.open_source.mem_nhds hp,
    (c.chart.continuousAt hp).eventually (ball_mem_nhds _ H.positive)] with q hq hh
  have hd : ‖c.chart q - c.chart p‖ < r := by rwa [← dist_eq_norm]
  rw [H.local_action hc hp ht hd,travel,add_sub_cancel,c.chart.left_inv hq]

end Access

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

