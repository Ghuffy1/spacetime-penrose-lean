module

public import JSPPenrose.LiftedExhaustionWeakContradiction
public import JSPPenrose.RegionalC1WeakModels

/-!
The lifted normalized exhaustion has a nonzero compact limit, while its
actual equations imply homogeneous local weak models and hence a zero
limit. This contradiction uses compact-uniform local data throughout.
The coordinate estimates are supplied by separate local estimate results.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem no_normalized_lifted_exhaustion_of_actual_equations
    {I : Type*} [Countable I] [PreconnectedSpace M] [NoncompactSpace M] (data : SmoothInitialData M) (centers : I → M)
    (region : I → Set SpatialPoint)
    (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (htarget : ∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) (centers patch)).target)
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (domain : ℕ → Set M) (raw corrected : ℕ → M → ℝ)
    (lift : M → ℝ) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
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
    (tailBound : M → ℝ)
    (htail : ∀ point, ∀ᶠ index in atTop, |raw index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0))
    (compact : Set M) (hcompactNormalization : IsCompact compact)
    (hnormalized : ∀ᶠ index in atTop, ∃ point ∈ compact ∩ domain index,
      |raw index point| = 1)
    (coefficient regularizer forcing : M → ℝ)
    (hcoefficient : Continuous coefficient) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (hregular : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (raw index) point)
    (hequation : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (raw index) point =
          data.regularizedLaplacianSource (raw index) coefficient
            (fun other => scale index * regularizer other)
            (fun other => scale index * forcing other) point)
    (hneumannCompact : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point : BoundaryPoint M, point.val ∈ compact →
        mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) = -scale index) :
    False := by
  have hliftCoordinate (patch : I) : ContDiffOn ℝ 1
      (lift ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) :=
    scalar_contDiffOn_extChart_region (by simp) lift (hlift.of_le (by simp))
      (centers patch) (htarget patch)
  have hneumann (point : BoundaryPoint M) : ∀ᶠ index in atTop,
      mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) =
        scale index * (-1) := by
    filter_upwards [hneumannCompact {point.val} isCompact_singleton] with index hindex
    simpa only [mul_neg_one] using hindex point (mem_singleton point.val)
  apply no_normalized_lifted_exhaustion_with_weak_models data centers region hcompact hconvex
    hunique htarget hcover domain raw corrected lift (hlift.of_le (by simp)) hliftCoordinate
    scale hscale hrelation hpointDomain hpatchDomain bound holder heventual (fun _ => -1) hneumann
    tailBound htail htailDecay compact hcompactNormalization hnormalized
  intro subsequence hsubsequence limit hlimit hcoordinate hnormal
  apply local_weak_coordinate_models_of_regional_C1_limit data centers region hcompact htarget hcover
    (raw ∘ subsequence) limit coefficient regularizer forcing lift
    hcoefficient hregularizer hforcing hlift hliftNeumann (scale ∘ subsequence)
    (hscale.comp hsubsequence.tendsto_atTop)
  · intro compact hcompact
    exact hsubsequence.tendsto_atTop.eventually (hregular compact hcompact)
  · intro compact hcompact
    exact hsubsequence.tendsto_atTop.eventually (hequation compact hcompact)
  · intro compact hcompact
    exact hsubsequence.tendsto_atTop.eventually (hneumannCompact compact hcompact)
  · exact hlimit
  · exact hnormal
  · exact fun patch => (hcoordinate patch).1
  · exact fun patch => (hcoordinate patch).2

end

end JSPPenrose
