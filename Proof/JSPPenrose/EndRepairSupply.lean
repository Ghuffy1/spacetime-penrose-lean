import JSPPenrose.EndConformal
import JSPPenrose.ChartSource
import JSPPenrose.SourceGerm
import JSPPenrose.ExhaustionCurvatureBound

/-! The chart estimate is an intrinsic lower bound for the repaired energy margin. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "∂ₑ" => partialDerivative

open scoped Manifold
open AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M}

open Bundle Manifold
variable {u : M → ℝ} {x : E}

open CoordinateInitialData
variable {p : M} {g k : TensorField}

variable {R : ℝ} {G K : Field}

variable {a : IntrinsicTensorField M} {v : E → ℝ}

variable {m A ε c : ℝ}
  (h : EndBand e R)
  (d : ChartRepair (e.metricInCoordinates data) (e.tensorInCoordinates data)
    m A R ε c G K v)

open FixedProfileJet.ExhaustionData

theorem chart_margin (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hx : x ∈ e.chart.target) :
    constraintMargin data (e.chart.symm x) =
      chartMargin (e.metricInCoordinates data) (e.tensorInCoordinates data) x := by
  rw [constraintMargin,e.intrinsicEnergyDensity_eq_coordinates data hx,
    e.intrinsicMomentumNormSq_eq_coordinates data hx,chartMargin]

theorem EndBand.weighted_margin (hx : R/2 < ‖x‖) :
    repairSupply G K v x ≤ v x ^ 5 * constraintMargin (h.repaired d) (e.chart.symm x) := by
  have hs := h.factor_smooth d.constant d.smooth
  have ht := h.target hx
  have hi := (h.joined d).conformal_energyMargin_lowerBound (pastedFactor e R v)
    hs (factor_pos d.bounds e R) (e.chart.symm x)
  obtain ⟨hg,hk,hv⟩ := h.joined_germ d hx
  rw [chart_source e _ hs ht,source_germ hg hk.eq_of_nhds hv,
    (h.joined_chart d hx).2.2] at hi
  have hm : (h.joined d).intrinsicEnergyDensity (e.chart.symm x) -
      Real.sqrt ((h.joined d).intrinsicMomentumNormSq (e.chart.symm x)) = margin G K x :=
    (chart_margin e (h.joined d) ht).trans (chartMargin_congr hg hk)
  rw [hm] at hi
  exact hi

theorem EndBand.outer_strict (hx : R/2 < ‖x‖)
    (hs : 0 < constraintMargin data (e.chart.symm x)) :
    0 < constraintMargin (h.repaired d) (e.chart.symm x) := by
  rw [chart_margin e _ (h.target hx)] at hs
  have hp : 0 < v x := zero_lt_one.trans_le (d.bounds _).1
  exact pos_of_mul_pos_right ((d.strict x hx hs).trans_le
    (h.weighted_margin d hx)) (pow_nonneg hp.le _)

theorem EndBand.far_margin (he : 0 < ε) :
    ∃ L > (0:ℝ), ∃ s : ℝ, ∀ z : E, s < ‖z‖ →
      L * ‖z‖^(-(4:ℝ)) ≤ constraintMargin (h.repaired d) (e.chart.symm z) := by
  have hr := h.pos
  refine ⟨ε*R/64/32,by positivity,max (R/2) (A*R),fun z hz => ?_⟩
  obtain ⟨ht,hu⟩ := max_lt_iff.mp hz
  have hi := (d.far z hu.le).trans (h.weighted_margin d ht)
  have hv : 0 < v z := zero_lt_one.trans_le (d.bounds _).1
  apply le_of_mul_le_mul_left _ (pow_pos hv 5)
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le (d.bounds _).2 5)
    (by positivity)) ?_
  convert hi using 1
  ring

end JSPPenrose.RestCorrection
