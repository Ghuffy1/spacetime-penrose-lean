module

public import JSPPenrose.ManifoldC1Limit
public import JSPPenrose.LocalNormalizedScalarEquation
public import JSPPenrose.ScalarEquationLimitGeneral
public import JSPPenrose.CoordinateTruncationExhaustion
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
An exhaustion sequence with a vanishing fixed lift has one global C1
subsequence. The compact normalization, intrinsic Neumann datum and
decaying tail bound are retained for the original sequence.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

theorem scalarFirstJetWithin_congr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {region : Set E} {first second : E → ℝ} (hequal : EqOn first second region) :
    EqOn (scalarFirstJetWithin region first) (scalarFirstJetWithin region second) region := by
  intro point hpoint
  simp only [scalarFirstJetWithin, hequal hpoint, fderivWithin_congr' hequal hpoint]

theorem tendstoUniformlyOn_smul_zero_of_compact
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {region : Set E} (hcompact : IsCompact region) {function : E → F}
    (hcontinuous : ContinuousOn function region) {scale : ℕ → ℝ}
    (hscale : Tendsto scale atTop (𝓝 0)) :
    TendstoUniformlyOn (fun index point => scale index • function point) (fun _ => 0) atTop region := by
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  let positiveBound := max 1 bound
  have hpositive : 0 < positiveBound := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  have hclose := Metric.tendsto_nhds.mp hscale (epsilon / positiveBound) (div_pos hepsilon hpositive)
  filter_upwards [hclose] with index hindex
  intro point hpoint
  have hscaleBound : |scale index| < epsilon / positiveBound := by
    simpa only [Real.dist_eq, sub_zero] using hindex
  calc
    dist 0 (scale index • function point) = |scale index| * ‖function point‖ := by
      rw [dist_zero_left, norm_smul, Real.norm_eq_abs]
    _ ≤ |scale index| * positiveBound := mul_le_mul_of_nonneg_left
      ((hbound point hpoint).trans (le_max_right _ _)) (abs_nonneg _)
    _ < (epsilon / positiveBound) * positiveBound := mul_lt_mul_of_pos_right hscaleBound hpositive
    _ = epsilon := div_mul_cancel₀ _ hpositive.ne'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_C1_limit_of_lifted_exhaustion
    {I : Type*} [Countable I] (data : SmoothInitialData M) (centers : I → M)
    (region : I → Set SpatialPoint)
    (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (htarget : ∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) (centers patch)).target)
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (domain : ℕ → Set M) (raw corrected : ℕ → M → ℝ)
    (lift : M → ℝ) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 lift)
    (hliftCoordinate : ∀ patch, ContDiffOn ℝ 1
      (lift ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop (𝓝 0))
    (hrelation : ∀ index point, point ∈ domain index →
      raw index point = corrected index point + scale index * lift point)
    (hpointDomain : ∀ point, ∀ᶠ index in atTop, point ∈ interior (domain index))
    (hpatchDomain : ∀ patch, ∀ᶠ index in atTop, ∀ point ∈ region patch,
      (extChartAt (𝓡∂ 3) (centers patch)).symm point ∈ domain index)
    (bound holder : I → ℝ)
    (heventual : ∀ patch, ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (corrected index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) ∧
      (∀ point ∈ region patch, ‖scalarFirstJetWithin (region patch)
        (corrected index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch) ∧
      ∀ first ∈ region patch, ∀ last ∈ region patch,
        dist (fderivWithin ℝ
            (corrected index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) first)
          (fderivWithin ℝ
            (corrected index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) last) ≤
          holder patch * dist first last ^ (1 / 2 : ℝ))
    (datum : BoundaryPoint M → ℝ)
    (hneumann : ∀ point : BoundaryPoint M, ∀ᶠ index in atTop,
      mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) =
        scale index * datum point)
    (tailBound : M → ℝ)
    (htail : ∀ point, ∀ᶠ index in atTop, |raw index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0)) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit ∧
      TendstoLocallyUniformly
        (fun index => zeroExtendedNormalize (domain (subsequence index)) (raw (subsequence index)) 1)
        limit atTop ∧
      (∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (raw (subsequence index)) point)
        atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) ∧
      (∀ patch,
        TendstoUniformlyOn
          (fun index => raw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
          (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ
            (raw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
          (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
          atTop (region patch)) ∧
      (∀ point : BoundaryPoint M,
        mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = 0) ∧
      Tendsto limit (cocompact M) (𝓝 0) := by
  let total (index : ℕ) : M → ℝ := zeroExtendedNormalize (domain index) (corrected index) 1
  have htotalCoordinate (patch : I) : ∀ᶠ index in atTop, EqOn
      (total index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      (corrected index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) := by
    filter_upwards [hpatchDomain patch] with index hindex
    intro point hpoint
    simp only [Function.comp_def, total, zeroExtendedNormalize,
      ite_eq_left (hindex point hpoint), div_one]
  have htotalEstimates (patch : I) : ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (total index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) ∧
      (∀ point ∈ region patch, ‖scalarFirstJetWithin (region patch)
        (total index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch) ∧
      ∀ first ∈ region patch, ∀ last ∈ region patch,
        dist (fderivWithin ℝ
            (total index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) first)
          (fderivWithin ℝ
            (total index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) last) ≤
          holder patch * dist first last ^ (1 / 2 : ℝ) := by
    filter_upwards [heventual patch, htotalCoordinate patch] with index hindex hequal
    have hderivative (point : SpatialPoint) (hpoint : point ∈ region patch) :
        fderivWithin ℝ (total index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
          (region patch) point =
        fderivWithin ℝ (corrected index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
          (region patch) point := fderivWithin_congr' hequal hpoint
    refine ⟨hindex.1.congr hequal, ?_, ?_⟩
    · intro point hpoint
      rw [scalarFirstJetWithin_congr hequal hpoint]
      exact hindex.2.1 point hpoint
    · intro first hfirst last hlast
      rw [hderivative first hfirst, hderivative last hlast]
      exact hindex.2.2 first hfirst last hlast
  obtain ⟨subsequence, hsubsequence, limit, hregular, _hlocal, hintrinsic, hcoordinate⟩ :=
    exists_intrinsic_C1_convergent_subsequence_of_eventual_holder data centers region
      hcompact hconvex hunique htarget hcover total bound holder (fun _ => (1 / 2 : ℝ))
      (fun _ => by norm_num) htotalEstimates
  have hsubscale : Tendsto (scale ∘ subsequence) atTop (𝓝 0) := hscale.comp hsubsequence.tendsto_atTop
  have hcorrectedRegular (point : M) : ∀ᶠ index in atTop,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (corrected (subsequence index)) point := by
    obtain ⟨patch, hsource, hneighborhood⟩ := hcover point
    filter_upwards [hsubsequence.tendsto_atTop.eventually (heventual patch)] with index hindex
    exact scalar_contMDiffAt_one_of_coordinate_region (corrected (subsequence index))
      (centers patch) point hsource (region patch) hneighborhood hindex.1
  let totalRaw (index : ℕ) : M → ℝ := zeroExtendedNormalize (domain index) (raw index) 1
  have hrawCoordinate (patch : I) : ∀ᶠ index in atTop, EqOn
      (raw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      (fun point => total (subsequence index) ((extChartAt (𝓡∂ 3) (centers patch)).symm point) +
        scale (subsequence index) * lift ((extChartAt (𝓡∂ 3) (centers patch)).symm point)) (region patch) := by
    filter_upwards [hsubsequence.tendsto_atTop.eventually (hpatchDomain patch)] with index hindex
    intro point hpoint
    dsimp only [Function.comp_apply]
    rw [hrelation (subsequence index) _ (hindex point hpoint)]
    simp only [total, zeroExtendedNormalize, ite_eq_left (hindex point hpoint), div_one]
  have hrawConvergence (patch : I) :
      TendstoUniformlyOn
        (fun index => raw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
        (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (region patch) ∧
      TendstoUniformlyOn
        (fun index => fderivWithin ℝ
          (raw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
        (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
        atTop (region patch) := by
    let liftCoordinate := lift ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm
    have hvalueLift := tendstoUniformlyOn_smul_zero_of_compact (hcompact patch)
      (hliftCoordinate patch).continuousOn hsubscale
    have hderivativeLift := tendstoUniformlyOn_smul_zero_of_compact (hcompact patch)
      ((hliftCoordinate patch).continuousOn_fderivWithin (hunique patch) le_rfl) hsubscale
    have hvalues := (hcoordinate patch).1.add hvalueLift
    have hderivatives := (hcoordinate patch).2.add hderivativeLift
    have hvalueLimit : TendstoUniformlyOn
        (fun index point => total (subsequence index) ((extChartAt (𝓡∂ 3) (centers patch)).symm point) +
          scale (subsequence index) * lift ((extChartAt (𝓡∂ 3) (centers patch)).symm point))
        (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (region patch) := by
      change TendstoUniformlyOn
        (fun index point => total (subsequence index) ((extChartAt (𝓡∂ 3) (centers patch)).symm point) +
          (scale ∘ subsequence) index • liftCoordinate point)
        (fun point => limit ((extChartAt (𝓡∂ 3) (centers patch)).symm point) + 0)
        atTop (region patch) at hvalues
      simpa only [Function.comp_def, liftCoordinate, smul_eq_mul, add_zero] using hvalues
    have hderivativeLimit : TendstoUniformlyOn
        (fun index point => fderivWithin ℝ
          (total (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) point +
          scale (subsequence index) • fderivWithin ℝ liftCoordinate (region patch) point)
        (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
        atTop (region patch) := by
      change TendstoUniformlyOn
        (fun index point => fderivWithin ℝ
          (total (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) point +
          (scale ∘ subsequence) index • fderivWithin ℝ liftCoordinate (region patch) point)
        (fun point => fderivWithin ℝ
          (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) point + 0)
        atTop (region patch) at hderivatives
      simpa only [Function.comp_def, add_zero] using hderivatives
    constructor
    · apply hvalueLimit.congr
      filter_upwards [hrawCoordinate patch] with index hindex point hpoint
      simpa only [smul_eq_mul] using (hindex hpoint).symm
    · apply hderivativeLimit.congr
      filter_upwards [hrawCoordinate patch,
        hsubsequence.tendsto_atTop.eventually (htotalEstimates patch)] with index hequal hestimate point hpoint
      have hderivativeEqual :
          fderivWithin ℝ (raw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
              (region patch) point =
            fderivWithin ℝ
              (fun other => total (subsequence index) ((extChartAt (𝓡∂ 3) (centers patch)).symm other) +
                scale (subsequence index) * lift ((extChartAt (𝓡∂ 3) (centers patch)).symm other))
              (region patch) point := fderivWithin_congr' hequal hpoint
      have hsum := fderivWithin_fun_add (hunique patch point hpoint)
        (hestimate.1.differentiableOn_one point hpoint)
        (((hliftCoordinate patch).differentiableOn_one point hpoint).const_mul (scale (subsequence index)))
      have hscaleDerivative := fderivWithin_const_mul (hunique patch point hpoint)
        ((hliftCoordinate patch).differentiableOn_one point hpoint) (scale (subsequence index))
      dsimp only [Function.comp_def] at hsum hscaleDerivative
      rw [hsum, hscaleDerivative] at hderivativeEqual
      exact hderivativeEqual.symm
  have htotalRawCoordinates (patch : I) :
      TendstoUniformlyOn
        (fun index => totalRaw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
        (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (region patch) := by
    apply (hrawConvergence patch).1.congr
    filter_upwards [hsubsequence.tendsto_atTop.eventually (hpatchDomain patch)] with index hindex point hpoint
    simp only [Function.comp_def, totalRaw, zeroExtendedNormalize,
      ite_eq_left (hindex point hpoint), div_one]
  have hrawLocal : TendstoLocallyUniformly (totalRaw ∘ subsequence) limit atTop :=
    locally_uniform_of_coordinate_limits centers region hcover (totalRaw ∘ subsequence) limit htotalRawCoordinates
  have hrawIntrinsic (point : M) : Tendsto
      (fun index => mvfderiv (I := 𝓡∂ 3) (raw (subsequence index)) point)
      atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)) := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hscaledLift : Tendsto
        (fun index => scale (subsequence index) • mvfderiv (I := 𝓡∂ 3) lift point)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_smul] using
        hsubscale.smul_const (mvfderiv (I := 𝓡∂ 3) lift point)
    have hsum := (hintrinsic point).add hscaledLift
    have hsumLimit : Tendsto
        (fun index => mvfderiv (I := 𝓡∂ 3) (total (subsequence index)) point +
          scale (subsequence index) • mvfderiv (I := 𝓡∂ 3) lift point)
        atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)) := by
      simpa only [add_zero] using hsum
    apply hsumLimit.congr'
    filter_upwards [hsubsequence.tendsto_atTop.eventually (hpointDomain point),
      hcorrectedRegular point] with index hpointDomain hcorrectedIndex
    have hrawGerm : raw (subsequence index) =ᶠ[𝓝 point]
        (fun other => corrected (subsequence index) other + scale (subsequence index) * lift other) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hpointDomain] with other hother
      exact hrelation (subsequence index) other hother
    have htotalGerm : total (subsequence index) =ᶠ[𝓝 point] corrected (subsequence index) := by
      simpa only [inv_one, one_mul] using zeroExtendedNormalize_eventuallyEq
        (domain (subsequence index)) (corrected (subsequence index)) 1
          (mem_interior_iff_mem_nhds.mp hpointDomain)
    have hsumDerivative : mvfderiv (I := 𝓡∂ 3)
      (fun other => corrected (subsequence index) other + scale (subsequence index) * lift other) point =
        mvfderiv (I := 𝓡∂ 3) (corrected (subsequence index)) point +
          scale (subsequence index) • mvfderiv (I := 𝓡∂ 3) lift point := by
      have hliftDifferentiable := (hlift.contMDiffAt (x := point)).mdifferentiableAt one_ne_zero
      have hscaledDifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
          (fun other => scale (subsequence index) * lift other) point :=
        mdifferentiableAt_const.mul hliftDifferentiable
      have hadd := mvfderiv_fun_add (I := 𝓡∂ 3)
        (g := corrected (subsequence index))
        (g' := fun other => scale (subsequence index) * lift other)
        (hcorrectedIndex.mdifferentiableAt one_ne_zero) hscaledDifferentiable
      have hscaled := mvfderiv_fun_mul (I := 𝓡∂ 3)
        (f := fun _ : M => scale (subsequence index)) (g := lift)
        (x := point) mdifferentiableAt_const hliftDifferentiable
      rw [hadd, hscaled]
      simp only [mvfderiv_const, smul_zero, add_zero]
    simpa only [mvfderiv_eq_of_eventuallyEq hrawGerm,
      mvfderiv_eq_of_eventuallyEq htotalGerm] using hsumDerivative.symm
  refine ⟨subsequence, hsubsequence, limit, hregular, hrawLocal, hrawIntrinsic, hrawConvergence, ?_, ?_⟩
  · intro point
    apply data.normalDerivative_eq_of_limit (raw ∘ subsequence) limit point 0 (hrawIntrinsic point.val)
    have hdatum : Tendsto (fun index => scale (subsequence index) * datum point) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using hsubscale.mul_const (datum point)
    exact hdatum.congr'
      ((hsubsequence.tendsto_atTop.eventually (hneumann point)).mono fun _ hequal => hequal.symm)
  · apply pointwise_limit_tends_zero_of_common_bound
      (fun point => hrawLocal.tendstoLocallyUniformlyOn.tendsto_at (mem_univ point)) ?_ htailDecay
    intro point
    filter_upwards [hsubsequence.tendsto_atTop.eventually (htail point),
      hsubsequence.tendsto_atTop.eventually (hpointDomain point)] with index htailIndex hpointIndex
    simpa only [Function.comp_def, totalRaw, zeroExtendedNormalize,
      ite_eq_left (interior_subset hpointIndex), div_one] using htailIndex

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem compact_normalization_of_zeroExtended_limit
    [FirstCountableTopology M] {domain : ℕ → Set M} {sequence : ℕ → M → ℝ}
    {subsequence : ℕ → ℕ} (hsubsequence : StrictMono subsequence) {limit : M → ℝ}
    (hlimit : Continuous limit)
    (hconvergence : TendstoLocallyUniformly
      (fun index => zeroExtendedNormalize (domain (subsequence index)) (sequence (subsequence index)) 1)
      limit atTop)
    (compact : Set M) (hcompact : IsCompact compact) (normalization : ℝ)
    (hnormalized : ∀ᶠ index in atTop, ∃ point ∈ compact ∩ domain index,
      |sequence index point| = normalization) :
    ∃ point ∈ compact, |limit point| = normalization := by
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp
    (hsubsequence.tendsto_atTop.eventually hnormalized)
  have hcompactConvergence :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcompact).mp
      (hconvergence.tendstoLocallyUniformlyOn.mono (subset_univ compact))
  have htailConvergence : TendstoUniformlyOn
      (fun index => zeroExtendedNormalize (domain (subsequence (index + threshold)))
        (sequence (subsequence (index + threshold))) 1) limit atTop compact := by
    intro entourage hentourage
    exact (tendsto_add_atTop_nat threshold).eventually (hcompactConvergence entourage hentourage)
  apply uniform_limit_attains_normalization hcompact hlimit.continuousOn htailConvergence
  intro index
  obtain ⟨point, hpoint, hvalue⟩ := hthreshold (index + threshold) (Nat.le_add_left threshold index)
  refine ⟨point, hpoint.1, ?_⟩
  simpa only [zeroExtendedNormalize, ite_eq_left hpoint.2, div_one] using hvalue

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem basepoint_value_of_zeroExtended_limit
    {domain : ℕ → Set M} {sequence : ℕ → M → ℝ} {subsequence : ℕ → ℕ}
    (hsubsequence : StrictMono subsequence) {limit : M → ℝ}
    (hconvergence : TendstoLocallyUniformly
      (fun index => zeroExtendedNormalize (domain (subsequence index)) (sequence (subsequence index)) 1)
      limit atTop)
    (point : M) (value : ℝ)
    (heventual : ∀ᶠ index in atTop, point ∈ domain index ∧ sequence index point = value) :
    limit point = value := by
  have hpointwise := hconvergence.tendstoLocallyUniformlyOn.tendsto_at (mem_univ point)
  have hconstant : Tendsto
      (fun index => zeroExtendedNormalize (domain (subsequence index)) (sequence (subsequence index)) 1 point)
      atTop (𝓝 value) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hsubsequence.tendsto_atTop.eventually heventual] with index hindex
    simp only [zeroExtendedNormalize, ite_eq_left hindex.1, div_one, hindex.2]
  exact tendsto_nhds_unique hpointwise hconstant

end

end JSPPenrose
