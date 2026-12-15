import JSPPenrose.ConstraintTail

/-! Global integrability of the flat constraints from integrability on the physical end. -/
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

theorem TailOrder.integrable_sub {f g : E → ℝ} {a s : ℝ}
    (h : TailOrder a (fun x => g x - f x)) (ha : 3 < a)
    (hf : Continuous f) (hg : IntegrableOn g {x : E | s < ‖x‖}) :
    Integrable f := by
  obtain ⟨C,hC,r,hr,hb⟩ := h
  let R := max r s
  let S := {x : E | R < ‖x‖}
  have he : closedBall (0:E) R ∪ S = univ := by
    apply eq_univ_of_forall
    intro x
    rcases le_or_gt ‖x‖ R with hx|hx
    · exact Or.inl (by simpa using hx)
    · exact Or.inr hx
  rw [← integrableOn_univ,← he,integrableOn_union]
  refine ⟨hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _),?_⟩
  have hR : 1 ≤ R := hr.trans (le_max_left _ _)
  have hw : IntegrableOn (fun x : E => C * ‖x‖ ^ (-a)) S := by
    apply integrableOn_of_power_decay hR ha hC
    · exact (measurable_const.mul (measurable_norm.pow_const _)).aestronglyMeasurable
    · intro x _
      exact le_of_eq (Real.norm_of_nonneg (by positivity))
  have hg' : IntegrableOn g S := hg.mono_set fun x hx =>
    (le_max_right r s).trans_lt (show R < ‖x‖ from hx)
  apply (hg'.norm.add hw).mono' hf.aestronglyMeasurable
  apply ae_restrict_of_forall_mem (isOpen_lt continuous_const continuous_norm).measurableSet
  intro x hx
  have hd := hb x ((le_max_left _ _).trans_lt hx)
  change ‖f x‖ ≤ ‖g x‖ + C * ‖x‖ ^ (-a)
  have hv := norm_le_norm_add_norm_sub' (f x) (g x)
  rw [norm_sub_rev (f x)] at hv
  exact hv.trans (add_le_add_right hd _)

structure TailConstraints (A H : Field) : Prop where
  energy : ∃ r : ℝ, IntegrableOn (energyDensity (toTensor (restore A)) (toTensor H))
    {x : E | r < ‖x‖}
  momentum : ∀ i : I, ∃ r : ℝ, IntegrableOn
    (fun x => momentumDensity (toTensor (restore A)) (toTensor H) x i)
    {x : E | r < ‖x‖}

theorem DecayPair.scalar_integrable (h : DecayPair A H σ) (hc : TailConstraints A H) :
    Integrable (linearScalar A) := by
  obtain ⟨_,hg⟩ := hc.energy
  exact h.energy_tail.integrable_sub (by linarith [h.rate])
    (regular_linearScalar h.metric).continuous (hg.const_mul 2)

theorem DecayPair.vector_integrable (h : DecayPair A H σ) (hc : TailConstraints A H) (i : I) :
    Integrable (linearMomentum H i) := by
  obtain ⟨_,hg⟩ := hc.momentum i
  exact (h.momentum_tail i).integrable_sub (by linarith [h.rate])
    (regular_linearMomentum h.tensor i).continuous hg

end JSPPenrose.RestCorrection
