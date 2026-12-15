module

public import JSPPenrose.CoordinateConstraints
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Sequences

/-!
Uniformly bounded, equicontinuous scalar two-jets on a compact set have
a uniformly convergent subsequence. The scalar value and both derivative
levels are extracted together with the same subsequence.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology BoundedContinuousFunction

abbrev ScalarJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)

def scalarJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (function : E → ℝ) (point : E) : ScalarJet E :=
  (function point, fderiv ℝ function point, fderiv ℝ (fderiv ℝ function) point)

def scalarJetWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (region : Set E) (function : E → ℝ) (point : E) : ScalarJet E :=
  (function point, fderivWithin ℝ function region point,
    fderivWithin ℝ (fderivWithin ℝ function region) region point)

theorem exists_uniformly_convergent_subsequence
    {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (sequence : ℕ → X → V) (hcontinuous : ∀ index, Continuous (sequence index))
    (hequicontinuous : Equicontinuous sequence)
    (bound : ℝ) (hbound : ∀ index point, ‖sequence index point‖ ≤ bound) :
    ∃ limit : X → V, Continuous limit ∧ ∃ subsequence : ℕ → ℕ,
      StrictMono subsequence ∧ TendstoUniformly (sequence ∘ subsequence) limit atTop := by
  let bundled (index : ℕ) : X →ᵇ V :=
    BoundedContinuousFunction.mkOfCompact ⟨sequence index, hcontinuous index⟩
  have hequi : Equicontinuous ((↑) : range bundled → X → V) := by
    intro point
    apply Metric.equicontinuousAt_iff_right.mpr
    intro epsilon hpositive
    have h := Metric.equicontinuousAt_iff_right.mp (hequicontinuous point) epsilon hpositive
    filter_upwards [h] with other hother
    rintro ⟨function, index, rfl⟩
    exact hother index
  have hcompact : IsCompact (closure (range bundled)) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : V) bound) (isCompact_closedBall _ _)
      (range bundled) (by
        rintro function point ⟨index, rfl⟩
        change dist (sequence index point) 0 ≤ bound
        simpa only [dist_zero_right] using hbound index point) hequi
  obtain ⟨limit, _, subsequence, hsubsequence, hlimit⟩ := hcompact.tendsto_subseq
    (fun index => subset_closure (mem_range_self index))
  refine ⟨limit, limit.continuous, subsequence, hsubsequence, ?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlimit

theorem scalarJet_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (function : E → ℝ) (point : E) {bound : ℝ}
    (hvalue : |function point| ≤ bound) (hfirst : ‖fderiv ℝ function point‖ ≤ bound)
    (hsecond : ‖fderiv ℝ (fderiv ℝ function) point‖ ≤ bound) :
    ‖scalarJet function point‖ ≤ bound := by
  change max ‖function point‖ (max ‖fderiv ℝ function point‖
    ‖fderiv ℝ (fderiv ℝ function) point‖) ≤ bound
  exact max_le (by simpa only [Real.norm_eq_abs] using hvalue) (max_le hfirst hsecond)

theorem exists_uniformly_convergent_scalarJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (region : Set E) (hcompact : IsCompact region)
    (sequence : ℕ → E → ℝ)
    (hcontinuous : ∀ index, ContinuousOn (scalarJet (sequence index)) region)
    (hequicontinuous : Equicontinuous (fun index (point : region) => scalarJet (sequence index) point))
    (bound : ℝ)
    (hvalue : ∀ index point, point ∈ region → |sequence index point| ≤ bound)
    (hfirst : ∀ index point, point ∈ region → ‖fderiv ℝ (sequence index) point‖ ≤ bound)
    (hsecond : ∀ index point, point ∈ region → ‖fderiv ℝ (fderiv ℝ (sequence index)) point‖ ≤ bound) :
    ∃ limit : region → ScalarJet E, Continuous limit ∧ ∃ subsequence : ℕ → ℕ,
      StrictMono subsequence ∧
      TendstoUniformly (fun index (point : region) => scalarJet (sequence (subsequence index)) point)
        limit atTop := by
  let : CompactSpace region := isCompact_iff_compactSpace.mp hcompact
  exact exists_uniformly_convergent_subsequence
    (fun index (point : region) => scalarJet (sequence index) point)
    (fun index => (hcontinuous index).domRestrict) hequicontinuous bound
    (fun index point => scalarJet_norm_le _ _ (hvalue index point point.property)
      (hfirst index point point.property) (hsecond index point point.property))

theorem equicontinuous_of_common_modulus
    {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]
    (sequence : ℕ → X → V) (modulus : ℝ → ℝ)
    (hmodulus : Tendsto modulus (𝓝 0) (𝓝 0))
    (hbound : ∀ first second index,
      dist (sequence index first) (sequence index second) ≤ modulus (dist first second)) :
    Equicontinuous sequence :=
  Metric.equicontinuous_of_continuity_modulus modulus hmodulus sequence hbound

theorem exists_uniformly_convergent_scalarJetWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (region : Set E) (hcompact : IsCompact region)
    (sequence : ℕ → E → ℝ)
    (hcontinuous : ∀ index, ContinuousOn (scalarJetWithin region (sequence index)) region)
    (hequicontinuous : Equicontinuous
      (fun index (point : region) => scalarJetWithin region (sequence index) point))
    (bound : ℝ) (hbound : ∀ index point, point ∈ region →
      ‖scalarJetWithin region (sequence index) point‖ ≤ bound) :
    ∃ limit : region → ScalarJet E, Continuous limit ∧ ∃ subsequence : ℕ → ℕ,
      StrictMono subsequence ∧
      TendstoUniformly (fun index (point : region) => scalarJetWithin region (sequence (subsequence index)) point)
        limit atTop := by
  let : CompactSpace region := isCompact_iff_compactSpace.mp hcompact
  exact exists_uniformly_convergent_subsequence
    (fun index (point : region) => scalarJetWithin region (sequence index) point)
    (fun index => (hcontinuous index).domRestrict) hequicontinuous bound
    (fun index point => hbound index point point.property)

end

end JSPPenrose
