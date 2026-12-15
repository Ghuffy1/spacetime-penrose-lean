module

public import JSPPenrose.CompactCoordinateCover
public import JSPPenrose.EventualManifoldScalarLimit

/-!
The normalization contradiction applies to totalized functions on expanding
domains when the coordinate estimates hold eventually on each compact
region. The asymptotically flat end supplies the coordinate cover.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem no_normalized_sequence_of_eventual_coordinate_bounds
    {I : Type*} [Countable I] [PreconnectedSpace M] [NoncompactSpace M]
    (data : SmoothInitialData M) (centers : I → M) (region : I → Set SpatialPoint)
    (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (htarget : ∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) (centers patch)).target)
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (sequence : ℕ → M → ℝ)
    (bound holder exponent : I → ℝ) (hexponent : ∀ patch, 0 < exponent patch)
    (heventual : ∀ patch, ∀ᶠ index in atTop,
      ContDiffOn ℝ 2 (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) ∧
      (∀ point ∈ region patch, ‖scalarJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch) ∧
      ∀ first ∈ region patch, ∀ second ∈ region patch,
        dist (fderivWithin ℝ (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
            (region patch) first)
          (fderivWithin ℝ (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
            (region patch) second) ≤
          holder patch * dist first second ^ exponent patch)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop (𝓝 0))
    (coefficient regularizer forcing : M → ℝ) (hcoefficient : Continuous coefficient)
    (hequation : ∀ point ∈ (𝓡∂ 3).interior M, ∀ᶠ index in atTop,
      -data.laplacian (sequence index) point = coefficient point *
        data.regularizedGradientNorm (sequence index) (fun other => scale index * regularizer other) point +
          scale index * forcing point)
    (hneumann : ∀ point : BoundaryPoint M, ∀ᶠ index in atTop,
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -scale index)
    (tailBound : M → ℝ) (htail : ∀ point, ∀ᶠ index in atTop, |sequence index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0))
    (normalizationRegion : Set M) (hnormalizationCompact : IsCompact normalizationRegion)
    (hnormalized : ∀ index, ∃ point ∈ normalizationRegion, |sequence index point| = 1) : False := by
  have hchartCover : (⋃ (center) (_ : center ∈ range centers),
      (chartAt (EuclideanHalfSpace 3) center).source) = univ := by
    apply eq_univ_of_forall
    intro point
    obtain ⟨patch, hsource, _⟩ := hcover point
    refine mem_iUnion.mpr ⟨centers patch, mem_iUnion.mpr ⟨mem_range_self patch, ?_⟩⟩
    simpa only [extChartAt_source] using hsource
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_countable_cover
    (EuclideanHalfSpace 3) hchartCover (countable_range centers)
  obtain ⟨subsequence, hsubsequence, limit, hregular, hlocal, hfirst, hsecond⟩ :=
    exists_intrinsic_C2_convergent_subsequence_of_eventual_holder data centers region
      hcompact hconvex hunique htarget hcover sequence bound holder exponent hexponent heventual
  have hpointwise (point : M) :
      Tendsto (fun index => sequence (subsequence index) point) atTop (𝓝 (limit point)) :=
    hlocal.tendstoLocallyUniformlyOn.tendsto_at (mem_univ point)
  have hlimitDecay := pointwise_limit_tends_zero_of_common_bound hpointwise
    (fun point => hsubsequence.tendsto_atTop.eventually (htail point)) htailDecay
  have huniform : TendstoUniformlyOn (sequence ∘ subsequence) limit atTop normalizationRegion :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hnormalizationCompact).mp
      hlocal.tendstoLocallyUniformlyOn
  obtain ⟨point, _, hvalue⟩ := uniform_limit_attains_normalization hnormalizationCompact
    hregular.continuous.continuousOn huniform (fun index => hnormalized (subsequence index))
  have hzero := data.zero_of_normalized_regularized_limit (sequence ∘ subsequence) limit hregular
    (scale ∘ subsequence) (hscale.comp hsubsequence.tendsto_atTop)
    coefficient regularizer forcing hcoefficient hfirst hsecond
    (fun point hpoint => hsubsequence.tendsto_atTop.eventually (hequation point hpoint))
    (fun point => hsubsequence.tendsto_atTop.eventually (hneumann point)) hlimitDecay point
  rw [hzero, abs_zero] at hvalue
  exact zero_ne_one hvalue

end

end JSPPenrose
