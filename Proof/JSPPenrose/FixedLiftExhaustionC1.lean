module

public import JSPPenrose.LiftedExhaustionC1

/-!
A fixed lift can be restored after extracting the corrected C1 sequence.
The original scalar then retains its prescribed Neumann datum and its
common decaying bound. Only first derivatives are passed to the limit.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

theorem tendstoUniformlyOn_add_fixed
    {X F : Type*} [NormedAddCommGroup F] {region : Set X}
    {sequence : ℕ → X → F} {limit : X → F}
    (hconvergence : TendstoUniformlyOn sequence limit atTop region) (fixed : X → F) :
    TendstoUniformlyOn (fun index point => sequence index point + fixed point)
      (fun point => limit point + fixed point) atTop region := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconvergence) epsilon hepsilon]
    with index hindex point hpoint
  simpa only [dist_add_right] using hindex point hpoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_C1_limit_of_fixed_lifted_exhaustion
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
    (hrelation : ∀ index point, point ∈ domain index →
      raw index point = corrected index point + lift point)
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
      mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) = datum point)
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
        mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = datum point) ∧
      Tendsto limit (cocompact M) (𝓝 0) := by
  obtain ⟨subsequence, hsubsequence, correctedLimit, hcorrectedLimit,
      _hcorrectedLocal, hcorrectedIntrinsic, hcorrectedCoordinate⟩ :=
    exists_intrinsic_C1_convergent_subsequence_of_eventual_holder data centers region
      hcompact hconvex hunique htarget hcover corrected bound holder (fun _ => (1 / 2 : ℝ))
      (fun _ => by norm_num) heventual
  let limit : M → ℝ := fun point => correctedLimit point + lift point
  have hlimit : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit := hcorrectedLimit.add hlift
  have hcorrectedRegular (point : M) : ∀ᶠ index in atTop,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (corrected (subsequence index)) point := by
    obtain ⟨patch, hsource, hneighborhood⟩ := hcover point
    filter_upwards [hsubsequence.tendsto_atTop.eventually (heventual patch)] with index hindex
    exact scalar_contMDiffAt_one_of_coordinate_region (corrected (subsequence index))
      (centers patch) point hsource (region patch) hneighborhood hindex.1
  have hrawCoordinate (patch : I) : ∀ᶠ index in atTop, EqOn
      (raw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      (fun point => corrected (subsequence index) ((extChartAt (𝓡∂ 3) (centers patch)).symm point) +
        lift ((extChartAt (𝓡∂ 3) (centers patch)).symm point)) (region patch) := by
    filter_upwards [hsubsequence.tendsto_atTop.eventually (hpatchDomain patch)] with index hindex
    intro point hpoint
    exact hrelation (subsequence index) _ (hindex point hpoint)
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
    have hvalues := tendstoUniformlyOn_add_fixed (hcorrectedCoordinate patch).1 liftCoordinate
    have hderivatives := tendstoUniformlyOn_add_fixed (hcorrectedCoordinate patch).2
      (fderivWithin ℝ liftCoordinate (region patch))
    have hlimitCoordinate : ContDiffOn ℝ 1
        (correctedLimit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) :=
      (hcorrectedLimit.comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := 1) (centers patch)).mono (htarget patch))).contDiffOn
    have hlimitDerivative (point : SpatialPoint) (hpoint : point ∈ region patch) :
        fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) point =
          fderivWithin ℝ (correctedLimit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
            (region patch) point + fderivWithin ℝ liftCoordinate (region patch) point := by
      change fderivWithin ℝ
        (fun other => correctedLimit ((extChartAt (𝓡∂ 3) (centers patch)).symm other) +
          lift ((extChartAt (𝓡∂ 3) (centers patch)).symm other)) (region patch) point = _
      exact fderivWithin_fun_add (hunique patch point hpoint)
        (hlimitCoordinate.differentiableOn_one point hpoint)
        ((hliftCoordinate patch).differentiableOn_one point hpoint)
    refine ⟨?_, ?_⟩
    · apply hvalues.congr
      filter_upwards [hrawCoordinate patch] with index hindex point hpoint
      exact (hindex hpoint).symm
    · have hderivativeLimit := hderivatives.congr_right
        (fun point hpoint => (hlimitDerivative point hpoint).symm)
      apply hderivativeLimit.congr
      filter_upwards [hrawCoordinate patch,
        hsubsequence.tendsto_atTop.eventually (heventual patch)] with index hequal hestimate point hpoint
      have hderivativeEqual :
          fderivWithin ℝ (raw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
              (region patch) point =
            fderivWithin ℝ
              (fun other => corrected (subsequence index) ((extChartAt (𝓡∂ 3) (centers patch)).symm other) +
                lift ((extChartAt (𝓡∂ 3) (centers patch)).symm other)) (region patch) point :=
        fderivWithin_congr' hequal hpoint
      have hsum := fderivWithin_fun_add (hunique patch point hpoint)
        (hestimate.1.differentiableOn_one point hpoint)
        ((hliftCoordinate patch).differentiableOn_one point hpoint)
      dsimp only [Function.comp_def] at hsum
      rw [hsum] at hderivativeEqual
      exact hderivativeEqual.symm
  let totalRaw (index : ℕ) : M → ℝ := zeroExtendedNormalize (domain index) (raw index) 1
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
    have hsum := (hcorrectedIntrinsic point).add_const (mvfderiv (I := 𝓡∂ 3) lift point)
    have hlimitDerivative : mvfderiv (I := 𝓡∂ 3) limit point =
        mvfderiv (I := 𝓡∂ 3) correctedLimit point + mvfderiv (I := 𝓡∂ 3) lift point := by
      exact mvfderiv_fun_add (I := 𝓡∂ 3) (g := correctedLimit) (g' := lift)
        ((hcorrectedLimit.contMDiffAt (x := point)).mdifferentiableAt one_ne_zero)
        ((hlift.contMDiffAt (x := point)).mdifferentiableAt one_ne_zero)
    rw [← hlimitDerivative] at hsum
    apply hsum.congr'
    filter_upwards [hsubsequence.tendsto_atTop.eventually (hpointDomain point),
      hcorrectedRegular point] with index hpointIndex hcorrectedIndex
    have hrawGerm : raw (subsequence index) =ᶠ[𝓝 point]
        (fun other => corrected (subsequence index) other + lift other) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hpointIndex] with other hother
      exact hrelation (subsequence index) other hother
    rw [mvfderiv_eq_of_eventuallyEq hrawGerm]
    have hadd := mvfderiv_fun_add (I := 𝓡∂ 3)
      (g := corrected (subsequence index)) (g' := lift)
      (hcorrectedIndex.mdifferentiableAt one_ne_zero)
      ((hlift.contMDiffAt (x := point)).mdifferentiableAt one_ne_zero)
    exact hadd.symm
  refine ⟨subsequence, hsubsequence, limit, hlimit, hrawLocal, hrawIntrinsic, hrawConvergence, ?_, ?_⟩
  · intro point
    apply data.normalDerivative_eq_of_limit (raw ∘ subsequence) limit point (datum point) (hrawIntrinsic point.val)
    apply tendsto_const_nhds.congr'
    exact (hsubsequence.tendsto_atTop.eventually (hneumann point)).mono fun _ hequal => hequal.symm
  · apply pointwise_limit_tends_zero_of_common_bound
      (fun point => hrawLocal.tendstoLocallyUniformlyOn.tendsto_at (mem_univ point)) ?_ htailDecay
    intro point
    filter_upwards [hsubsequence.tendsto_atTop.eventually (htail point),
      hsubsequence.tendsto_atTop.eventually (hpointDomain point)] with index htailIndex hpointIndex
    simpa only [Function.comp_def, totalRaw, zeroExtendedNormalize,
      ite_eq_left (interior_subset hpointIndex), div_one] using htailIndex

end

end JSPPenrose
