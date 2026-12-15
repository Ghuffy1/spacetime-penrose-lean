module

public import JSPPenrose.AnalyticPatchFirstJet
public import JSPPenrose.FixedLiftExhaustionC1

/-!
Classical solutions on cofinally exhausting domains, together with a
common continuous decaying bound, have a global C1 limit with the
original Neumann datum. The coordinate derivative estimates are derived
from the actual scalar equation before extraction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_C1_limit_of_cofinal_scalar_solutions
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (coefficient regularizer forcing lift : M → ℝ)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (domain : ℕ → Set M) (sequence : ℕ → M → ℝ)
    (hcofinal : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, compact ⊆ interior (domain index))
    (hregular : ∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index))
    (hequation : ∀ index point, point ∈ interior (domain index) →
      (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian (sequence index) point =
        data.regularizedLaplacianSource (sequence index) coefficient regularizer forcing point)
    (hneumann : ∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1)
    (tailBound : M → ℝ) (htailContinuous : Continuous tailBound)
    (htail : ∀ index point, point ∈ domain index → |sequence index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0)) :
    ∃ centers : Set M, centers.Countable ∧ ∃ region : centers → Set SpatialPoint,
      (∀ patch, IsCompact (region patch)) ∧
      (∀ patch, Convex ℝ (region patch)) ∧
      (∀ patch, UniqueDiffOn ℝ (region patch)) ∧
      (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) patch.val).target) ∧
      (∀ point, ∃ patch : centers,
        point ∈ (extChartAt (𝓡∂ 3) patch.val).source ∧
        region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) patch.val point)) ∧
      ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit ∧
        TendstoLocallyUniformly
          (fun index => zeroExtendedNormalize (domain (subsequence index)) (sequence (subsequence index)) 1)
          limit atTop ∧
        (∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
          atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) ∧
        (∀ patch,
          TendstoUniformlyOn
            (fun index => sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) patch.val).symm)
            (limit ∘ (extChartAt (𝓡∂ 3) patch.val).symm) atTop (region patch) ∧
          TendstoUniformlyOn
            (fun index => fderivWithin ℝ
              (sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch))
            (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch))
            atTop (region patch)) ∧
        (∀ point : BoundaryPoint M,
          mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = -1) ∧
        Tendsto limit (cocompact M) (𝓝 0) ∧
        ∀ point, |limit point| ≤ tailBound point := by
  let corrected : ℕ → M → ℝ := fun index point => sequence index point - lift point
  have hpointDomain (point : M) : ∀ᶠ index in atTop, point ∈ interior (domain index) := by
    filter_upwards [hcofinal {point} isCompact_singleton] with index hindex
    exact hindex (mem_singleton point)
  have hregularCompact (compact : Set M) (hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point ∈ compact,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) point := by
    filter_upwards [hcofinal compact hcompact] with index hindex
    intro point hpoint
    exact (hregular index).contMDiffAt (mem_interior_iff_mem_nhds.mp (hindex hpoint))
  have htailCompact (compact : Set M) (hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point ∈ compact, |sequence index point| ≤ tailBound point := by
    filter_upwards [hcofinal compact hcompact] with index hindex
    intro point hpoint
    exact htail index point (interior_subset (hindex hpoint))
  have hvalueCompact (compact : Set M) (hcompact : IsCompact compact) :
      ∃ bound ≥ (0 : ℝ), ∀ᶠ index in atTop, ∀ point ∈ compact, |sequence index point| ≤ bound := by
    obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn htailContinuous.continuousOn
    refine ⟨max 0 bound, le_max_left _ _, ?_⟩
    filter_upwards [htailCompact compact hcompact] with index hindex
    intro point hpoint
    have htailBound : |tailBound point| ≤ bound := by
      simpa only [Real.norm_eq_abs] using hbound point hpoint
    exact (hindex point hpoint).trans ((le_abs_self _).trans
      (htailBound.trans (le_max_right _ _)))
  have hcorrectedCompact (compact : Set M) (_hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point ∈ compact,
        corrected index =ᶠ[𝓝 point] fun other => sequence index other - (1 : ℝ) * lift other := by
    apply Eventually.of_forall
    intro index point _
    apply Eventually.of_forall
    intro other
    simp only [corrected, one_mul]
  have hequationCompact (compact : Set M) (hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point ∈ compact, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (sequence index) point = data.regularizedLaplacianSource (sequence index) coefficient
          (fun other => (1 : ℝ) * regularizer other) (fun other => (1 : ℝ) * forcing other) point := by
    filter_upwards [hcofinal compact hcompact] with index hindex
    intro point hpoint hinterior
    simpa only [one_mul] using hequation index point (hindex hpoint) hinterior
  have hneumannCompact (compact : Set M) (hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point : BoundaryPoint M, point.val ∈ compact →
        mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -(1 : ℝ) := by
    filter_upwards [hcofinal compact hcompact] with index hindex
    intro point hpoint
    exact hneumann index point (hindex hpoint)
  obtain ⟨centers, hcountable, region, hcompact, hconvex, hunique, htarget, hcover, bound, hestimates⟩ :=
    endChart.exists_countable_corrected_firstJet_cover data coefficient regularizer forcing lift
      hcoefficient hregularizer hforcing hlift (fun point => (hregularizerPositive point).ne')
      sequence corrected (fun _ => 1) (Eventually.of_forall fun _ => by norm_num)
      hregularCompact hvalueCompact hcorrectedCompact hequationCompact hneumannCompact hliftNeumann
  let : Countable centers := hcountable.to_subtype
  have hpatchDomain (patch : centers) : ∀ᶠ index in atTop,
      ∀ point ∈ region patch, (extChartAt (𝓡∂ 3) patch.val).symm point ∈ domain index := by
    have himage : IsCompact ((extChartAt (𝓡∂ 3) patch.val).symm '' region patch) :=
      (hcompact patch).image_of_continuousOn ((continuousOn_extChartAt_symm patch.val).mono (htarget patch))
    filter_upwards [hcofinal _ himage] with index hindex
    intro point hpoint
    exact interior_subset (hindex ⟨point, hpoint, rfl⟩)
  have hliftCoordinate (patch : centers) :
      ContDiffOn ℝ 1 (lift ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch) :=
    scalar_contDiffOn_extChart_region (by norm_num : (1 : ℕ∞ω) ≤ ∞) lift
      (hlift.of_le (by norm_num)) patch.val (htarget patch)
  have htailPoint (point : M) : ∀ᶠ index in atTop, |sequence index point| ≤ tailBound point := by
    filter_upwards [hpointDomain point] with index hindex
    exact htail index point (interior_subset hindex)
  have hneumannPoint (point : BoundaryPoint M) : ∀ᶠ index in atTop,
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1 := by
    filter_upwards [hpointDomain point.val] with index hindex
    exact hneumann index point hindex
  obtain ⟨subsequence, hsubsequence, limit, hlimit, hlocal, hintrinsic, hcoordinate, hnormal, hdecay⟩ :=
    exists_C1_limit_of_fixed_lifted_exhaustion data (fun patch : centers => patch.val) region
      hcompact hconvex hunique htarget hcover domain sequence corrected lift
      (hlift.of_le (by norm_num)) hliftCoordinate
      (fun _ _ _ => by dsimp only [corrected]; ring) hpointDomain hpatchDomain bound bound hestimates
      (fun _ => -1) hneumannPoint tailBound htailPoint htailDecay
  refine ⟨centers, hcountable, region, hcompact, hconvex, hunique, htarget, hcover,
    subsequence, hsubsequence, limit, hlimit, hlocal, hintrinsic, hcoordinate, hnormal, hdecay, ?_⟩
  intro point
  apply le_of_tendsto
    ((hlocal.tendstoLocallyUniformlyOn.tendsto_at (mem_univ point)).abs)
  filter_upwards [hsubsequence.tendsto_atTop.eventually (hpointDomain point)] with index hindex
  simpa only [zeroExtendedNormalize, ite_eq_left (interior_subset hindex), div_one] using
    htail (subsequence index) point (interior_subset hindex)

end

end JSPPenrose
