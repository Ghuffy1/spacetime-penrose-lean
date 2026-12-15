import JSPPenrose.RepairedTail
import JSPPenrose.ExteriorCurvatureIntegral
import JSPPenrose.ConformalConstraintIntegrability

/-! The repaired rest end has the required decay and integrable constraints under the dominant energy condition. -/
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

variable {m R ε : ℝ}

open FixedProfileJet.Exterior

omit [T2Space M] in
theorem RepairedTail.end_decay
    (h : RepairedTail (e.metricInCoordinates data) (e.tensorInCoordinates data) m R ε) :
    e.HasRequiredDecay data := by
  refine ⟨1,by norm_num,h.decay 2,?_⟩
  rw [show (1:ℝ) + 1 = 2 by norm_num]
  exact h.form 1

local instance repairedMeas : MeasurableSpace M := borel M
local instance repairedBorel : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
theorem RepairedTail.chart_integrable
    (h : RepairedTail (e.metricInCoordinates data) (e.tensorInCoordinates data) m R ε)
    (hd : data.SatisfiesDominantEnergyCondition) :
    ∃ s : ℝ, IntegrableOn (data.intrinsicEnergyDensity ∘ e.chart.symm) {z : E | s < ‖z‖} := by
  obtain ⟨r,hr⟩ := h.exact_tail
  let a := max e.radius r
  have ha : 0 < a := e.radius_pos.trans_le (le_max_left _ _)
  have ht (z : E) (hz : a < ‖z‖) : z ∈ e.chart.target := by
    rw [e.chart_target]
    exact (le_max_left _ _).trans_lt hz
  have he : FirstOrderEnd (e.metricInCoordinates data) 1 a :=
    ⟨by norm_num,ha,h.decay 1,e.metricInCoordinates_symmetric data,
      fun z hz => e.metricInCoordinates_contDiffAt data (ht z hz),
      fun z hz => (e.metricInCoordinates_posDef data (ht z hz)).det_pos.ne'⟩
  let f := data.intrinsicEnergyDensity ∘ e.chart.symm
  have hf : ContinuousOn f {z : E | a < ‖z‖} :=
    data.intrinsicEnergyDensity_smooth.continuous.comp_continuousOn
      (e.chart.continuousOn_symm.mono (fun z hz => ht z hz))
  have hp (z : E) (_hz : a < ‖z‖) : 0 ≤ 2 * f z :=
    mul_nonneg (by norm_num) ((Real.sqrt_nonneg _).trans (hd _))
  have hi (z : E) (hz : a < ‖z‖) : 2 * f z = coordinateScalarCurvature (e.metricInCoordinates data) z := by
    have hu : e.tensorInCoordinates data z = 0 :=
      (hr z ((le_max_right _ _).trans_lt hz)).2
    rw [show f z = _ from e.intrinsicEnergyDensity_eq_coordinates data (ht z hz)]
    simp [energyDensity,tensorTrace,tensorNormSq,hu]
    ring
  obtain ⟨u,_,hu⟩ := he.scalar_integrable h.energy
    (show ContinuousOn (fun z => 2*f z) {z : E | a < ‖z‖} from continuousOn_const.mul hf) hp hi
  refine ⟨u,?_⟩
  have hh := hu.const_mul (1/2:ℝ)
  simpa [IntegrableOn,Function.comp_def,← mul_assoc,f] using hh

variable [ConnectedSpace M]

theorem RepairedTail.integrable
    (h : RepairedTail (e.metricInCoordinates data) (e.tensorInCoordinates data) m R ε)
    (hc : e.compactSet.Nonempty) (hd : data.SatisfiesDominantEnergyCondition) :
    data.HasIntegrableConstraints := by
  rw [data.hasIntegrableConstraints_iff_energy_of_dominantEnergy hd]
  obtain ⟨s,hs⟩ := h.chart_integrable hd
  obtain ⟨r,_,hr,hi⟩ := e.exists_radius_integrableOn_outerTail_iff data h.end_decay
  have hk := e.isCompact_compl_outerTail data h.end_decay hc (hr.trans (le_max_left r s))
  rw [data.continuous_integrable_iff_compl_compact data.intrinsicEnergyDensity_smooth.continuous hk,
    compl_compl,hi _ (le_max_left _ _) _ data.intrinsicEnergyDensity_smooth.continuous]
  exact hs.mono_set (fun z hz => show s < ‖z‖ from (le_max_right r s).trans_lt hz)

end JSPPenrose.RestCorrection
