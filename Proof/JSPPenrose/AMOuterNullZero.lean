import JSPPenrose.AMOuterNullEnergy
import JSPPenrose.AMOuterNullBand

/-! Green comparison and pointwise vanishing of the nonsingular nonnegative divergence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Null

variable [T2Space X] [ConnectedSpace X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

variable (H : Equations R) (he : (𝓡∂ 3).boundary X = ∅)
include H he

lemma comparison (e : AsymptoticEnd X) {η f w g : X → ℝ}
    (hη : C∞ η) (hf : C∞ f) (hc : HasCompactSupport η)
    (hw : Integrable w d.volume) (hg : Integrable g d.volume)
    (hwb : ∀ x, w x ≤ η x * d.vectorDivergence (weighted R) x)
    (hgb : ∀ x, |∂₃ η x (corrected R f x)| ≤ g x) :
    (∫ x, w x ∂d.volume) ≤ ∫ x, g x ∂d.volume := by
  have hG : Regular (d.gradient f) := fun y => d.gradient_smooth (hf y)
  have hr : Regular (corrected R f) := fun y =>
    (weighted_reg H y).sub_section (flux_reg R hG y)
  obtain ⟨hi,hz⟩ := compact_green d e hr hη hc (by simp [he])
  have hub : w ≤ d.vectorGreenIntegrand (corrected R f) η + g := by
    intro x
    have hx : x ∈ (𝓡∂ 3).interior X := by
      by_contra h
      have hb : x ∈ (𝓡∂ 3).boundary X := ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).mpr h
      simp [he] at hb
    have hd : d.vectorDivergence (corrected R f) x = d.vectorDivergence (weighted R) x := by
      rw [corrected,d.vectorDivergence_sub ((weighted_reg H x).mdifferentiableAt (by simp))
        ((flux_reg R hG x).mdifferentiableAt (by simp)),H.gauge x hG (hess_symm d hx hf),sub_zero]
    rw [Pi.add_apply,vectorGreenIntegrand,hd]
    linarith only [hwb x,(abs_le.mp (hgb x)).1]
  have hb := integral_mono hw (hi.add hg) hub
  simp only [Pi.add_apply] at hb
  rw [integral_add hi hg,hz,zero_add] at hb
  exact hb

theorem zero (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (h : SmallFlux e R ℓ) (hu : ∀ x, 0 < R.u x) (x : X) :
    d.vectorDivergence (weighted R) x = 0 := by
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  let : d.volume.IsOpenPosMeasure := d.volume_isOpenPosMeasure
  let F := d.vectorDivergence (weighted R)
  by_contra hh
  have ha : 0 < F x := lt_of_le_of_ne (nonnegative H (hu x)) (Ne.symm hh)
  have hs : ContinuousAt F x := (d.vectorDivergence_smoothAt (weighted_reg H x)).continuousAt
  have hb : ∀ᶠ y in 𝓝 x, F x / 2 < F y := hs.eventually (lt_mem_nhds (half_lt_self ha))
  obtain ⟨K,hk,hsub,hK⟩ := local_compact_nhds hb
  let w := K.indicator (fun _ => F x / 2)
  have hw : Integrable w d.volume := (integrable_indicator_iff hK.measurableSet).mpr
    (continuousOn_const.integrableOn_compact hK)
  have hw0 : 0 ≤ w := by
    intro y
    by_cases hy : y ∈ K
    · rw [show w y = F x / 2 from indicator_of_mem hy _]
      exact (half_pos ha).le
    rw [show w y = 0 from indicator_of_notMem hy _]
    exact le_rfl
  let ε := ∫ y, w y ∂d.volume
  have hε : 0 < ε := by
    unfold ε
    rw [integral_pos_iff_support_of_nonneg hw0 hw]
    refine Measure.measure_pos_of_mem_nhds d.volume (mem_of_superset hk ?_)
    intro y hy
    exact show w y ≠ 0 by rw [show w y = F x / 2 from indicator_of_mem hy _]; exact (half_pos ha).ne'
  have hb : 0 ≤ bandConstant := by unfold bandConstant; positivity
  let δ := ε / (bandConstant + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : bandConstant * δ < ε := by
    unfold δ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨r,_,hr⟩ := e.exists_radius_volumeDensity_bounds d hd
  have hl : Tendsto (fun L : ℝ => L / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4)
  obtain ⟨L,A,hinside,hb',hvol⟩ := (((hl.eventually (plateau_large e hd (constant_limit d))).and
    ((within_large e hd hK).and ((flux_band hd h hδ).and (eventually_gt_atTop r))))).exists
  have hL : 0 < L := by linarith [A.positive]
  have B := A.inc (show L/4 ≤ L by linarith)
  apply ((allowance_small d B.far hδ (fun z hz => (hr z (hvol.trans_le hz)).2)).trans_lt hδ').not_ge
  refine comparison H he e B.test_reg (A.gauge_reg ℓ) (B.compact hd hc) hw
    (allowance_finite d B.far _) ?_ (hb' A)
  intro y
  by_cases hy : y ∈ K
  · have hy' : F x / 2 < F y := hsub hy
    rw [show w y = F x / 2 from indicator_of_mem hy _,(B.test_one (hinside hy)).self_of_nhds,one_mul]
    exact hy'.le
  rw [show w y = 0 from indicator_of_notMem hy _]
  exact mul_nonneg (test_range e L y).1 (nonnegative H (hu y))

end Null

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
