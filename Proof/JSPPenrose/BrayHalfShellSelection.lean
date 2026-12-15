import JSPPenrose.BrayHalfCoarseShell

/-! Simultaneous truncation and outer-layer estimates for a pair. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t h ρ : ℝ}


structure Selection (ρ t C R r : ℝ) (f g : SpatialPoint → ℝ) (m : ℝ) : Prop where
  lower : R*ρ ≤ r
  upper : r ≤ R/16
  small : pairEnergy (side r) f g + low r f m + low r g 0 ≤ t * store (R*ρ) R f g
  first : osc (transition R) f m ≤ C*R^2*store (R*ρ) R f g
  second : osc (transition R) g 0 ≤ C*R^2*store (R*ρ) R f g

theorem selection (ht : 0 < t) :
    ∃ ρ ∈ Ioc (0:ℝ) (1/16), ∃ C > (0:ℝ), ∀ R > (0:ℝ), ∀ f g : SpatialPoint → ℝ,
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∃ r m, Selection ρ t C R r f g m := by
  obtain ⟨ρ,hρ,h⟩ := cheap ht
  obtain ⟨C,hC,hc⟩ := coarse hρ ht
  refine ⟨ρ,hρ,C,hC,fun R hR f g hf hg => ?_⟩
  obtain ⟨r,m,hl,hu,hp⟩ := h R hR f g hf hg
  have hρ' := hρ.1
  have hr : 0 < r := by linarith [show 0 < R*ρ by positivity]
  have hi := pairEnergy_mono hf hg (band_bdd _ _)
    ((ring_le_connector hr).trans (connector_le_buffer hr))
  have hj := (low_le_price r f g m).trans hp
  have hf' := energy_nn (band (R*ρ) (R*5)) f
  have hg' := energy_nn (band (R*ρ) (R*5)) g
  have hn := low_nn R g 0
  refine ⟨r/16,m,hl,by linarith,?_,?_,?_⟩
  · exact (add_le_add (add_le_add hi le_rfl) le_rfl).trans hp
  · apply hc R _ hR hl (by linarith) f hf m _
    · linarith [low_nn (r/16) g 0]
    unfold store pairEnergy
    linarith
  · apply hc R _ hR hl (by linarith) g hg 0 _
    · linarith [low_nn (r/16) f m]
    unfold store pairEnergy
    linarith

end JSPPenrose.BrayHalf.Shell
