import JSPPenrose.BentSplice

/-! A controlled transition from an arbitrary timelike end to its static rest metric. -/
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

theorem timelike_bend (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (hd : e.HasRequiredDecay data) (hi : data.HasIntegrableConstraints)
    (he : data.SatisfiesDominantEnergyCondition) (h : ‖q.momentum‖ < q.energy) :
    ∃ B : ℝ, 6 < B ∧ ∃ S : Set FirstData, PositiveFamily S ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ R : ℝ in atTop, ∃ G K : Field,
        BentSplice (e.metricInCoordinates data) (e.tensorInCoordinates data)
          q.mass B R η S G K := by
  obtain ⟨b,hb,_,_,hs⟩ := timelike_splice q hd hi he h
  obtain ⟨W⟩ := b.bend_window
  refine ⟨W.outer,W.large,flatFamily ∪ W.values,flatFamily_positive.union W.values_compact,
    fun η hη => ?_⟩
  filter_upwards [hs (1/20) η (by norm_num) hη,(original_constraints hd hi).flat,
    eventually_gt_atTop b.m] with R hR hf hr
  obtain ⟨G,K,hg⟩ := hR
  obtain ⟨H,L,ha⟩ := W.scaled_bend hr.le
  rw [← hb]
  exact ⟨_,_,join_bend W (b.positive.trans hr) hg ha hf⟩

end JSPPenrose.RestCorrection
