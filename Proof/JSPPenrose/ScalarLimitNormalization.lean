module

public import JSPPenrose.ScalarC2Compactness
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
A normalization attained in a fixed compact set survives uniform
convergence. A common tail bound also passes to a pointwise limit.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped Topology

theorem uniform_limit_attains_normalization
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {region : Set X} (hcompact : IsCompact region)
    {sequence : ℕ → X → ℝ} {limit : X → ℝ} {normalization : ℝ}
    (hcontinuous : ContinuousOn limit region)
    (hconverges : TendstoUniformlyOn sequence limit atTop region)
    (hnormalized : ∀ index, ∃ point ∈ region, |sequence index point| = normalization) :
    ∃ point ∈ region, |limit point| = normalization := by
  choose points hpoints hvalues using hnormalized
  obtain ⟨point, hpoint, subsequence, hsubsequence, hpointLimit⟩ :=
    hcompact.tendsto_subseq hpoints
  have huniform : TendstoUniformlyOn (sequence ∘ subsequence) limit atTop region := by
    intro entourage hentourage
    exact hsubsequence.tendsto_atTop.eventually (hconverges entourage hentourage)
  have hwithin : Tendsto (points ∘ subsequence) atTop (𝓝[region] point) := by
    exact tendsto_nhdsWithin_iff.mpr
      ⟨hpointLimit, Eventually.of_forall (fun index => hpoints (subsequence index))⟩
  have hvalueLimit := (huniform.tendsto_comp (hcontinuous point hpoint) hwithin).abs
  have hconstant : Tendsto
      (fun index => |sequence (subsequence index) (points (subsequence index))|)
      atTop (𝓝 normalization) := by
    simpa only [hvalues] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => normalization) atTop (𝓝 normalization))
  exact ⟨point, hpoint, tendsto_nhds_unique hvalueLimit hconstant⟩

theorem pointwise_limit_preserves_bound
    {X : Type*} {sequence : ℕ → X → ℝ} {limit bound : X → ℝ}
    (hconverges : ∀ point, Tendsto (fun index => sequence index point) atTop (𝓝 (limit point)))
    (hbound : ∀ point, ∀ᶠ index in atTop, |sequence index point| ≤ bound point) :
    ∀ point, |limit point| ≤ bound point := by
  intro point
  exact le_of_tendsto (hconverges point).abs (hbound point)

theorem pointwise_limit_tends_zero_of_common_bound
    {X : Type*} [TopologicalSpace X] {sequence : ℕ → X → ℝ} {limit bound : X → ℝ}
    (hconverges : ∀ point, Tendsto (fun index => sequence index point) atTop (𝓝 (limit point)))
    (hbound : ∀ point, ∀ᶠ index in atTop, |sequence index point| ≤ bound point)
    (hdecay : Tendsto bound (cocompact X) (𝓝 0)) :
    Tendsto limit (cocompact X) (𝓝 0) := by
  have hlimitBound := pointwise_limit_preserves_bound hconverges hbound
  exact squeeze_zero_norm (fun point => by
    simpa only [Real.norm_eq_abs] using hlimitBound point) hdecay

end

end JSPPenrose
