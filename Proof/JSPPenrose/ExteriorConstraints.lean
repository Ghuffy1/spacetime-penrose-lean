import JSPPenrose.TailExtension

/-! Passing the asymptotic constraints and charges across the auxiliary cutoff. -/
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

variable {A H : Field} {σ : ℝ}
variable {r : ℝ} {g k : TensorField}

def OnEnd (f : E → ℝ) : Prop :=
  ∃ r : ℝ, IntegrableOn f {x : E | r < ‖x‖}

theorem OnEnd.replace {f u : E → ℝ} (h : OnEnd f)
    (he : ∀ z : E, r < ‖z‖ → f z = u z) : OnEnd u := by
  obtain ⟨s,hs⟩ := h
  refine ⟨max s r,?_⟩
  have hm := hs.mono_set (show {x : E | max s r < ‖x‖} ⊆ {x : E | s < ‖x‖}
    from fun x hx => (le_max_left s r).trans_lt (show max s r < ‖x‖ from hx))
  apply hm.congr
  apply ae_restrict_of_forall_mem (isOpen_lt continuous_const continuous_norm).measurableSet
  exact fun z hz => he z ((le_max_right s r).trans_lt hz)

structure ExteriorConstraints (g k : TensorField) (r : ℝ) : Prop where
  positive : 0 < r
  smooth : ∀ x : E, r < ‖x‖ → ContDiffAt ℝ ∞ g x
  smoothK : ∀ x : E, r < ‖x‖ → ContDiffAt ℝ ∞ k x
  symm : ∀ x : E, r < ‖x‖ → ∀ i j, g x i j = g x j i
  symmK : ∀ x : E, r < ‖x‖ → ∀ i j, k x i j = k x j i
  decay : ∃ σ : ℝ, 1/2 < σ ∧ TensorDecay 2 σ (fun x => g x - 1) ∧
    TensorDecay 1 (σ+1) k
  energy : OnEnd (energyDensity g k)
  momentum : ∀ i, OnEnd (fun z => momentumDensity g k z i)

def offset (r : ℝ) (g : TensorField) := extend r (fun x => g x - 1)

theorem ExteriorConstraints.extends_decay (h : ExteriorConstraints g k r) :
    ∃ σ, DecayPair (offset r g) (extend r k) σ := by
  obtain ⟨σ,hs,hg,hk⟩ := h.decay
  refine ⟨σ,extend_regular h.positive (fun x hx => (h.smooth x hx).sub contDiffAt_const),
    extend_regular h.positive h.smoothK,extend_symm h.positive ?_,
    extend_symm h.positive h.symmK,hs,tensorDecay_of_coordinate_tail_eq
      (extend_equal h.positive _ ) hg,tensorDecay_of_coordinate_tail_eq
      (extend_equal h.positive k) hk⟩
  intro x hx i j
  simp only [Matrix.sub_apply,h.symm x hx i j,Matrix.one_apply,eq_comm (a := i) (b := j)]

theorem ExteriorConstraints.extends_sources (h : ExteriorConstraints g k r) :
    TailConstraints (offset r g) (extend r k) := by
  have hg := extend_metric h.positive g
  have hk := extend_equal h.positive k
  constructor
  · exact h.energy.replace (r := 3*r) fun z hz => (energyDensity_congr
      (coordinate_tail_germ _ hg hz) (coordinate_tail_germ _ hk hz)).symm
  · exact fun i => (h.momentum i).replace (r := 3*r) fun z hz => (momentumDensity_congr
      (coordinate_tail_germ _ hg hz) (coordinate_tail_germ _ hk hz) i).symm

theorem ExteriorConstraints.charged (h : ExteriorConstraints g k r) (q : ADMCharges g k) :
    Charged (offset r g) (extend r k) q.energy q.momentum := by
  let d := q.ofCoordinateTailEq (3*r) (extend_metric h.positive g) (extend_equal h.positive k)
  exact ⟨h.extends_decay,h.extends_sources,d.energy_limit,d.momentum_limit⟩

end JSPPenrose.RestCorrection
