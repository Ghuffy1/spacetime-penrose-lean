module

public import JSPPenrose.VectorWeakChain
public import EllipticPdes.Analysis.SmoothCutoff
public import Mathlib.Analysis.Normed.Group.Bounded

/-! A local smooth joint formula composed with an actual weak graph. -/

@[expose] public section

namespace JSPPenrose.VectorWeakChain

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology NNReal ContDiff
open EllipticPdes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {measure : Measure E} [measure.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem comp_of_compact_image {region : Opens E} {u : E → F} {G : E → E →L[ℝ] F}
    (hweak : HasWeakFDerivOn region u G measure) (target : Opens F)
    (function : F → ℝ) (hfunction : ContDiffOn ℝ 1 function target)
    (compact : Set F) (hcompact : IsCompact compact) (hinside : compact ⊆ target)
    (himage : ∀ point ∈ region, u point ∈ compact) :
    HasWeakFDerivOn region (fun point => function (u point))
      (fun point => (fderiv ℝ function (u point)).comp (G point)) measure := by
  obtain ⟨neighborhood, hneighborhood, hcompactNeighborhood, hneighborhoodInside⟩ :=
    exists_compact_between hcompact target.isOpen hinside
  obtain ⟨cutoff, hcutoff, hcutoffCompact, hsupport, hone, _⟩ :=
    exists_contDiff_one_on_compact hneighborhood target.isOpen hneighborhoodInside
  let localized : F → ℝ := fun point => cutoff point * function point
  have hsmooth : ContDiff ℝ 1 localized := by
    rw [contDiff_iff_contDiffAt]
    intro point
    by_cases hpoint : point ∈ tsupport cutoff
    · exact (hcutoff.contDiffAt.of_le (by simp)).mul
        (hfunction.contDiffAt (target.isOpen.mem_nhds (hsupport hpoint)))
    · have hzero : cutoff =ᶠ[𝓝 point] (0 : F → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hpoint
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero] with other hother
      simp only [localized, hother, Pi.zero_apply, zero_mul]
  have hlocalizedCompact : HasCompactSupport localized := hcutoffCompact.mul_right
  obtain ⟨bound, hbound⟩ := (hlocalizedCompact.fderiv ℝ).exists_bound_of_continuous
    (hsmooth.continuous_fderiv one_ne_zero)
  let derivativeBound : ℝ≥0 := ⟨max bound 0, le_max_right _ _⟩
  have hbounded : ∀ point, ‖fderiv ℝ localized point‖ ≤ (derivativeBound : ℝ) :=
    fun point => (hbound point).trans (le_max_left _ _)
  have hequal (point : F) (hpoint : point ∈ compact) : localized =ᶠ[𝓝 point] function := by
    filter_upwards [isOpen_interior.mem_nhds (hcompactNeighborhood hpoint)] with other hother
    simp only [localized, hone other (interior_subset hother), one_mul]
  have hcomposition := comp_of_bounded_derivative hweak localized hsmooth derivativeBound hbounded
  apply hcomposition.congr_ae
  · filter_upwards [ae_restrict_mem region.isOpen.measurableSet] with point hpoint
    exact (hequal _ (himage point hpoint)).eq_of_nhds
  · filter_upwards [ae_restrict_mem region.isOpen.measurableSet] with point hpoint
    rw [(hequal _ (himage point hpoint)).fderiv_eq]

end

end JSPPenrose.VectorWeakChain
