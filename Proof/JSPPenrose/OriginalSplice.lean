import JSPPenrose.StrongSplice
import JSPPenrose.OriginalCharges

/-! The annular replacement from the given end to a reference carrying the same ADM four-vector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

open scoped Manifold
open AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M}

structure ChartSplice (g k u v : TensorField) (R ε η : ℝ) (G K : Field) : Prop where
  regular : Regular G ∧ Regular K
  symmetric : Symmetric G ∧ Symmetric K
  inner : ∀ z : E, R/2 < ‖z‖ → ‖z‖ ≤ R → toTensor G z = g z ∧ toTensor K z = k z
  outer : ∀ z : E, 4*R ≤ ‖z‖ → toTensor G z = u z ∧ toTensor K z = v z
  bound : FirstClose R ε G K
  positive : ∀ z : E, R ≤ ‖z‖ → ‖z‖ ≤ 4*R → (toTensor G z).PosDef ∧
    ∀ w : E, (1-ε)*‖w‖^2 ≤ normForm (toTensor G z) w ∧
      normForm (toTensor G z) w ≤ (1+ε)*‖w‖^2
  deficit : ∀ z : E, R ≤ ‖z‖ → ‖z‖ ≤ 4*R → -η ≤ R^3 * margin G K z

variable {u v : TensorField} {s : ℝ}

theorem extended_margin (hs : 0 < s) (hd : ∀ x : E, s < ‖x‖ → dominantEnergyAt u v x)
    {x : E} (hx : 3*s < ‖x‖) :
    0 ≤ margin (restore (offset s u)) (extend s v) x := by
  rw [← dec_iff_margin]
  apply (dominantEnergyAt_congr (coordinate_tail_germ _ (extend_metric hs u) hx)
    (coordinate_tail_germ _ (extend_equal hs v) hx)).mpr
  exact hd x (by linarith)

theorem original_splice (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (hd : e.HasRequiredDecay data) (hi : data.HasIntegrableConstraints)
    (he : data.SatisfiesDominantEnergyCondition)
    (ref : ExteriorConstraints u v s) (hdec : ∀ x : E, s < ‖x‖ → dominantEnergyAt u v x)
    (charge : ADMCharges u v) (hc : charge.energy = q.energy) (hp : charge.momentum = q.momentum)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∃ G K : Field, ChartSplice (e.metricInCoordinates data)
      (e.tensorInCoordinates data) u v R ε η G K := by
  have hr := ref.charged charge
  rw [hc,hp] at hr
  filter_upwards [(original_charges q hd hi).strong_splice hr hε hη,
    eventually_gt_atTop (6*e.radius),eventually_gt_atTop (3*s)] with R hR h₁ h₂
  obtain ⟨G,K,hf,h⟩ := hR
  have hpos := e.radius_pos
  refine ⟨G,K,h.regular,h.symmetric,?_,?_,hf,h.positive,?_⟩
  · intro z hz hz'
    obtain ⟨ha,hb⟩ := h.inside z hz'
    have hx : 3*e.radius < ‖z‖ := by linarith
    exact ⟨ha.trans (extend_metric hpos _ z hx),hb.trans (extend_equal hpos _ z hx)⟩
  · intro z hz
    obtain ⟨ha,hb⟩ := h.outside z hz
    have hx : 3*s < ‖z‖ := by linarith
    exact ⟨ha.trans (extend_metric ref.positive _ z hx),hb.trans (extend_equal ref.positive _ z hx)⟩
  · intro z hz hz'
    exact h.deficit z hz hz' (original_margin he (by linarith))
      (extended_margin ref.positive hdec (h₂.trans_le hz))

end JSPPenrose.RestCorrection
