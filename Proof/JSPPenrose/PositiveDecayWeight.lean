module

public import JSPPenrose.RegularizedEnergyCondition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Smooth positive scalar weights with prescribed polynomial decay on the
asymptotic end. A compactly supported cutoff glues the Euclidean weight
to a positive constant near the compact core.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

def euclideanDecayWeight (rate : ℝ) (point : SpatialPoint) : ℝ :=
  (1 + ‖point‖ ^ 2) ^ (-(rate / 2))

theorem euclideanDecayWeight_pos (rate : ℝ) (point : SpatialPoint) :
    0 < euclideanDecayWeight rate point := by
  exact Real.rpow_pos_of_pos (by positivity) _

theorem euclideanDecayWeight_contDiff (rate : ℝ) :
    ContDiff ℝ ∞ (euclideanDecayWeight rate) := by
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne (by intro point; positivity)

theorem euclideanDecayWeight_le_one (rate : ℝ) (hrate : 0 ≤ rate) (point : SpatialPoint) :
    euclideanDecayWeight rate point ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖point‖]) (by linarith)

theorem euclideanDecayWeight_le_rpow (rate : ℝ) (hrate : 0 ≤ rate)
    (point : SpatialPoint) (hpoint : 0 < ‖point‖) :
    euclideanDecayWeight rate point ≤ ‖point‖ ^ (-rate) := by
  calc
    _ ≤ (‖point‖ ^ 2) ^ (-(rate / 2)) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpoint) (by linarith) (by linarith)
    _ = ‖point‖ ^ (-rate) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg point)]
      congr 1
      ring

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem exists_smooth_positive_radial_extension (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (radial : SpatialPoint → ℝ) (hradial : ContDiff ℝ ∞ radial)
    (hradialValues : ∀ point ∈ endChart.chart.target, 0 < radial point ∧ radial point ≤ 1) :
    ∃ weight : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ weight ∧
      (∀ point, 0 < weight point ∧ weight point ≤ 1) ∧
      ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
        ∀ point : SpatialPoint, radius < ‖point‖ →
          weight (endChart.chart.symm point) = radial point := by
  let : SigmaCompactSpace M := endChart.sigmaCompactSpace
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨container, hcontainer, hinside, _⟩ :=
    exists_compact_between endChart.compactSet_isCompact isOpen_univ (subset_univ _)
  obtain ⟨cutoff, hone, hzero, hcutoff⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) endChart.compactSet_isCompact.isClosed hinside (n := (⊤ : ℕ∞))
  let weight : M → ℝ := fun point => cutoff point +
    (1 - cutoff point) * radial (endChart.chart point)
  have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ weight := by
    intro point
    by_cases hsource : point ∈ endChart.chart.source
    · have hchart := endChart.chart_smooth.contMDiffAt (endChart.chart.open_source.mem_nhds hsource)
      have hradialPoint := hradial.contMDiff.contMDiffAt.comp point hchart
      exact cutoff.contMDiff.contMDiffAt.add ((contMDiffAt_const.sub cutoff.contMDiff.contMDiffAt).mul hradialPoint)
    · have hcore : point ∈ endChart.compactSet := by
        simpa only [endChart.chart_source, mem_compl_iff, not_not] using hsource
      have honeSmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 : ℝ)) point :=
        contMDiffAt_const
      apply honeSmooth.congr_of_eventuallyEq
      filter_upwards [hone.filter_mono (nhds_le_nhdsSet hcore)] with other hother
      simp only [weight, hother, sub_self, zero_mul, add_zero]
  have hvalues (point : M) : 0 < weight point ∧ weight point ≤ 1 := by
    by_cases hsource : point ∈ endChart.chart.source
    · obtain ⟨hpositive, hupper⟩ := hradialValues _ (endChart.chart.map_source hsource)
      have hcutoffPoint := hcutoff point
      dsimp only [weight]
      constructor
      · by_cases hone : cutoff point = 1
        · simp only [hone, sub_self, zero_mul, add_zero, zero_lt_one]
        · have hgap : 0 < 1 - cutoff point := sub_pos.mpr (lt_of_le_of_ne hcutoffPoint.2 hone)
          exact add_pos_of_nonneg_of_pos hcutoffPoint.1 (mul_pos hgap hpositive)
      · have hproduct := mul_le_mul_of_nonneg_left hupper (sub_nonneg.mpr hcutoffPoint.2)
        linarith
    · have hcore : point ∈ endChart.compactSet := by
        simpa only [endChart.chart_source, mem_compl_iff, not_not] using hsource
      have honePoint : cutoff point = 1 :=
        (hone.filter_mono (nhds_le_nhdsSet hcore)).self_of_nhds
      simp only [weight, honePoint, sub_self, zero_mul, add_zero, zero_lt_one, le_refl, and_self]
  obtain ⟨tailRadius, _, havoids⟩ := endChart.exists_radius_avoiding_compact data hdecay hcontainer
  let radius := max endChart.radius tailRadius
  have hrend : endChart.radius ≤ radius := le_max_left _ _
  refine ⟨weight, hsmooth, hvalues, radius, endChart.radius_pos.trans_le hrend, hrend, ?_⟩
  intro point hpoint
  have htarget : point ∈ endChart.chart.target := by
    simpa only [endChart.chart_target, mem_ofPred_eq] using hrend.trans_lt hpoint
  have hcutoffZero : cutoff (endChart.chart.symm point) = 0 :=
    hzero _ (havoids point ((le_max_right _ _).trans_lt hpoint))
  simp only [weight, hcutoffZero, sub_zero, one_mul, zero_add, endChart.chart.right_inv htarget]

theorem exists_smooth_positive_radial_weight (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (rate : ℝ) (hrate : 0 ≤ rate) :
    ∃ weight : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ weight ∧
      (∀ point, 0 < weight point ∧ weight point ≤ 1) ∧
      ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
        ∀ point : SpatialPoint, radius < ‖point‖ →
          weight (endChart.chart.symm point) = euclideanDecayWeight rate point :=
  endChart.exists_smooth_positive_radial_extension data hdecay (euclideanDecayWeight rate)
    (euclideanDecayWeight_contDiff rate)
    (fun point _ => ⟨euclideanDecayWeight_pos rate point, euclideanDecayWeight_le_one rate hrate point⟩)

theorem exists_smooth_positive_decay_weight (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (rate : ℝ) (hrate : 0 ≤ rate) :
    ∃ weight : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ weight ∧
      (∀ point, 0 < weight point ∧ weight point ≤ 1) ∧
      DerivativeDecay 0 rate (weight ∘ endChart.chart.symm) := by
  obtain ⟨weight, hsmooth, hvalues, radius, hradius, _, htail⟩ :=
    endChart.exists_smooth_positive_radial_weight data hdecay rate hrate
  refine ⟨weight, hsmooth, hvalues, 1, by norm_num, radius, hradius, ?_⟩
  intro order horder point hpoint
  have hzero : order = 0 := Nat.eq_zero_of_le_zero horder
  subst order
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def, one_mul]
  rw [htail point hpoint, Real.norm_of_nonneg (euclideanDecayWeight_pos rate point).le]
  exact euclideanDecayWeight_le_rpow rate hrate point (hradius.trans hpoint)

end AsymptoticEnd

end

end JSPPenrose
