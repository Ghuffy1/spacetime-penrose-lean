module

public import JSPPenrose.HalfSpaceC1Extension
public import JSPPenrose.C1CompactSmoothApproximation
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.Algebra.Support
public import EllipticPdes.Analysis.SmoothCutoff

/-! Simultaneous smooth approximation on compact subsets of a closed half-space. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_smooth_first_derivative_approximation_on_compact
    {function : ℝ × E → F}
    (hfunction : ContDiffOn ℝ 1 function {point : ℝ × E | 0 ≤ point.1})
    (compact : Set (ℝ × E)) (hcompact : IsCompact compact)
    (hinside : compact ⊆ {point : ℝ × E | 0 ≤ point.1})
    {error : ℝ} (herror : 0 < error) :
    ∃ smooth : ℝ × E → F, ContDiff ℝ ∞ smooth ∧
      (∀ point ∈ compact, ‖smooth point - function point‖ < error) ∧
      ∀ point ∈ compact,
        ‖fderiv ℝ smooth point -
          fderivWithin ℝ function {other : ℝ × E | 0 ≤ other.1} point‖ < error := by
  obtain ⟨hextension, hagree, hderivative⟩ := halfSpaceC1Extension_contDiff hfunction
  obtain ⟨radius, hradius, hball⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : ℝ × E)
  let bump : ContDiffBump (0 : ℝ × E) :=
    ⟨radius, radius + 1, hradius, lt_add_one radius⟩
  let localized := fun point => bump point • halfSpaceC1Extension function point
  have hlocalized : ContDiff ℝ 1 localized := bump.contDiff.smul hextension
  have hsupport : HasCompactSupport localized := bump.hasCompactSupport.smul_right
  obtain ⟨smooth, hsmooth, hvalue, hfirst⟩ :=
    exists_smooth_value_derivative_approximation hlocalized hsupport herror
  have hlocal (point : ℝ × E) (hpoint : point ∈ compact) :
      localized =ᶠ[𝓝 point] halfSpaceC1Extension function := by
    filter_upwards [bump.eventuallyEq_one_of_mem_ball (hball hpoint)] with other hother
    simp only [localized, hother, Pi.one_apply, one_smul]
  refine ⟨smooth, hsmooth, ?_, ?_⟩
  · intro point hpoint
    simpa only [(hlocal point hpoint).self_of_nhds, hagree (hinside hpoint)] using hvalue point
  · intro point hpoint
    simpa only [(hlocal point hpoint).fderiv_eq, hderivative point (hinside hpoint)] using hfirst point

theorem exists_local_halfSpace_C1_extension
    {function : ℝ × E → F} {region : Set (ℝ × E)} (hregion : IsOpen region)
    (hfunction : ContDiffOn ℝ 1 function (region ∩ {point : ℝ × E | 0 ≤ point.1}))
    (compact : Set (ℝ × E)) (hcompact : IsCompact compact) (hinside : compact ⊆ region) :
    ∃ extension : ℝ × E → F, ContDiff ℝ 1 extension ∧
      ∀ point ∈ compact ∩ {other : ℝ × E | 0 ≤ other.1},
        extension =ᶠ[𝓝[{other : ℝ × E | 0 ≤ other.1}] point] function := by
  obtain ⟨larger, hlarger, hlargerCompact, hlargerInside⟩ :=
    exists_compact_between hcompact hregion hinside
  obtain ⟨cutoff, hcutoff, hsupport, hsupportInside, hone, _⟩ :=
    EllipticPdes.exists_contDiff_one_on_compact hlarger hregion hlargerInside
  let localized := fun point => cutoff point • function point
  have hlocalized : ContDiffOn ℝ 1 localized {point : ℝ × E | 0 ≤ point.1} := by
    intro point hpoint
    by_cases hin : point ∈ region
    · have hproduct := ((hcutoff.of_le (by simp)).contDiffWithinAt (s :=
        region ∩ {other : ℝ × E | 0 ≤ other.1})).smul (hfunction point ⟨hin, hpoint⟩)
      apply hproduct.mono_of_mem_nhdsWithin
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (hregion.mem_nhds hin)) self_mem_nhdsWithin
    · have hout : point ∉ tsupport cutoff := fun h => hin (hsupportInside h)
      have hzero : localized =ᶠ[𝓝[{other : ℝ × E | 0 ≤ other.1}] point] 0 := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (notMem_tsupport_iff_eventuallyEq.mp hout)] with other hother
        simp only [localized, hother, zero_smul, Pi.zero_apply]
      exact (contDiffWithinAt_const (c := (0 : F))).congr_of_eventuallyEq_of_mem hzero hpoint
  obtain ⟨hextension, hagree, _⟩ := halfSpaceC1Extension_contDiff hlocalized
  refine ⟨halfSpaceC1Extension localized, hextension, ?_⟩
  intro point hpoint
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds (hlargerCompact hpoint.1))]
    with other hhalf hlarge
  rw [hagree hhalf]
  simp only [localized, hone other (interior_subset hlarge), one_smul]

theorem exists_local_smooth_first_derivative_approximation
    {function : ℝ × E → F} {region : Set (ℝ × E)} (hregion : IsOpen region)
    (hfunction : ContDiffOn ℝ 1 function (region ∩ {point : ℝ × E | 0 ≤ point.1}))
    (compact : Set (ℝ × E)) (hcompact : IsCompact compact) (hinside : compact ⊆ region)
    {error : ℝ} (herror : 0 < error) :
    ∃ smooth : ℝ × E → F, ContDiff ℝ ∞ smooth ∧
      (∀ point ∈ compact ∩ {other : ℝ × E | 0 ≤ other.1}, ‖smooth point - function point‖ < error) ∧
      ∀ point ∈ compact ∩ {other : ℝ × E | 0 ≤ other.1},
        ‖fderiv ℝ smooth point -
          fderivWithin ℝ function {other : ℝ × E | 0 ≤ other.1} point‖ < error := by
  obtain ⟨extension, hextension, hagree⟩ :=
    exists_local_halfSpace_C1_extension hregion hfunction compact hcompact hinside
  obtain ⟨radius, hradius, hball⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : ℝ × E)
  let bump : ContDiffBump (0 : ℝ × E) :=
    ⟨radius, radius + 1, hradius, lt_add_one radius⟩
  let localized := fun point => bump point • extension point
  have hlocalized : ContDiff ℝ 1 localized := bump.contDiff.smul hextension
  have hsupport : HasCompactSupport localized := bump.hasCompactSupport.smul_right
  obtain ⟨smooth, hsmooth, hvalue, hderivative⟩ :=
    exists_smooth_value_derivative_approximation hlocalized hsupport herror
  have hlocal (point : ℝ × E) (hpoint : point ∈ compact) : localized =ᶠ[𝓝 point] extension := by
    filter_upwards [bump.eventuallyEq_one_of_mem_ball (hball hpoint)] with other hother
    simp only [localized, hother, Pi.one_apply, one_smul]
  have hunique : UniqueDiffOn ℝ {point : ℝ × E | 0 ≤ point.1} := by
    apply uniqueDiffOn_convex
      ((convex_Ici (0 : ℝ)).linear_preimage (ContinuousLinearMap.fst ℝ ℝ E).toLinearMap)
    refine ⟨(1, 0), mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num : (0 : ℝ) < (1 : ℝ)))
      (fun _ h => h.le)
  refine ⟨smooth, hsmooth, ?_, ?_⟩
  · intro point hpoint
    simpa only [(hlocal point hpoint.1).self_of_nhds,
      (hagree point hpoint).self_of_nhdsWithin hpoint.2] using hvalue point
  · intro point hpoint
    have hequal := (hagree point hpoint).fderivWithin_eq_of_mem (𝕜 := ℝ) hpoint.2
    rw [hextension.differentiable_one.differentiableAt.fderivWithin (hunique point hpoint.2)] at hequal
    simpa only [(hlocal point hpoint.1).fderiv_eq, hequal] using hderivative point

end

end JSPPenrose
