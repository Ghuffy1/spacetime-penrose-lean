import CutWeakComparison

/-! A solution of the first equation with constant load on the cut
bounds every solution whose load has the same absolute bound.
For a prescribed second field the same barrier bounds every actual
gradient-dependent first solution at the given viscosity and capillarity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance orderCutMeas : MeasurableSpace M := borel M
local instance orderCutBorel : BorelSpace M := ⟨rfl⟩

theorem cut_uniform_source_envelope (data : SmoothInitialData M) {Ω : Set M} (hc : IsCompact (closure Ω))
    (n : ℝ) (hn : 0 < n) (Z : M → ℝ) (hz : Continuous Z)
    (ν τ B : ℝ) (hν : 0 < ν) (hτ : 0 < τ) (hB : 0 ≤ B) :
    let J := valueMap data hc
    let F := profileFluxFunctional data hc n hn Z hz
    let D := dirichletForm data hc
    let C := compactRestrictionLp data (closure Ω) hc (fun _ => B) continuous_const
    ∃ W : IntrinsicH1 data Ω hc,
      (∀ w, F W w + ν*D W w + τ*inner ℝ (J W) (J w) = inner ℝ C (J w)) ∧
      (∀ᵐ q ∂data.volume, |J W q| ≤ B/τ) ∧
      ∀ (u : IntrinsicH1 data Ω hc) (s : Lp ℝ 2 data.volume), (∀ᵐ q ∂data.volume, |s q| ≤ B) →
        (∀ w, F u w + ν*D u w + τ*inner ℝ (J u) (J w) = inner ℝ s (J w)) →
          ∀ᵐ q ∂data.volume, |J u q| ≤ J W q := by
  intro J F D C
  let principal := viscousProfilePrincipal data hc n hn Z hz ν τ
  obtain ⟨inv, right, _, _⟩ := exists_lipschitz_inverse_of_stronglyMonotone principal
    (min ν τ) (Real.exp 1 + (|ν|+|τ-ν|)) (lt_min hν hτ) (by positivity)
    (viscousProfilePrincipal_strongly_monotone data hc n hn Z hz ν τ hν hτ)
    (viscousProfilePrincipal_lipschitz data hc n hn Z hz ν τ)
  let W := inv (J.adjoint C)
  have eqn (w) : F W w + ν*D W w + τ*inner ℝ (J W) (J w) = inner ℝ C (J w) := by
    rw [←J.adjoint_inner_left w C, ←right (J.adjoint C)]
    exact (viscousProfilePrincipal_pairing data hc n hn Z hz ν τ W w).symm
  have crep := compactRestrictionLp_ae data (closure Ω) hc (fun _ => B) continuous_const
  change (C : M → ℝ) =ᵐ[data.volume] (closure Ω).indicator (fun _ => B) at crep
  have cbound : ∀ᵐ q ∂data.volume, |C q| ≤ B := by
    filter_upwards [crep] with q eq
    by_cases hq : q ∈ closure Ω
    · simp [eq, hq, abs_of_nonneg hB]
    · simpa [eq, hq] using hB
  refine ⟨W, eqn, profile_weak_abs_value_le data hc n hn Z hz ν τ B hν.le hτ hB W C cbound eqn, ?_⟩
  have upper (u : IntrinsicH1 data Ω hc) (s : Lp ℝ 2 data.volume) (bound : ∀ᵐ q ∂data.volume, s q ≤ B)
      (eq : ∀ w, F u w + ν*D u w + τ*inner ℝ (J u) (J w) = inner ℝ s (J w)) :
      ∀ᵐ q ∂data.volume, J u q ≤ J W q := by
    apply cut_weak_comparison data hc n hn Z hz ν τ hν.le hτ u W
    intro w pos
    rw [eq, eqn, L2.inner_def, L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) s (J w)) (L2.integrable_inner (𝕜 := ℝ) C (J w))
    filter_upwards [crep, pos, bound, valueMap_zero_off_closure data hc w] with q constant positive hs off
    by_cases hq : q ∈ closure Ω
    · rw [Real.inner_apply, Real.inner_apply, constant, indicator_of_mem hq]
      exact mul_le_mul_of_nonneg_right hs positive
    · have zero : J w q = 0 := off hq
      simp only [Real.inner_apply, zero, mul_zero, le_refl]
  intro u s bound eq
  have above := upper u s (bound.mono (fun q h => (le_abs_self _).trans h)) eq
  have below := upper (-u) (-s) (by
    filter_upwards [bound, Lp.coeFn_neg s] with q h neg
    rw [neg, Pi.neg_apply]
    exact (neg_le_abs (s q)).trans h) (by
      intro w
      change profileFluxFunctional data hc n hn Z hz (-u) w + ν*D (-u) w + τ*inner ℝ (J (-u)) (J w) = _
      rw [profileFluxFunctional_neg, neg_apply, map_neg, neg_apply, map_neg, inner_neg_left, inner_neg_left]
      have h := eq w
      change F u w + ν*D u w + τ*inner ℝ (J u) (J w) = inner ℝ s (J w) at h
      change -(F u w) + ν*(-(D u w)) + τ*(-inner ℝ (J u) (J w)) = -inner ℝ s (J w)
      linarith only [h])
  filter_upwards [above, below, Lp.coeFn_neg (J u)] with q hi lo neg
  rw [map_neg, neg, Pi.neg_apply] at lo
  exact abs_le.mpr ⟨neg_le.mp lo, hi⟩

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1

namespace JSPPenrose.FixedProfileJet
open ManifoldMixedGraph IntrinsicH1 OuterAtlas
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance preparedOrderMeas : MeasurableSpace M := borel M
local instance preparedOrderBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_first_order_barriers (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geom : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D) ⊆ D, ∀ (n : ℝ) (hn : 0 < n) (Z : M → ℝ)
      (hz : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D), ∃ z : C(M,ℝ), EqOn z Z D ∧
      ∃ B ≥ (0 : ℝ), ∀ ν > (0 : ℝ), ∀ τ > (0 : ℝ),
      let J := valueMap data hc
      let F := profileFluxFunctional data hc n hn z z.continuous
      let S := profileSourceWithin data hc D unique inside n hn Z hz
      let C := compactRestrictionLp data (closure (interior D)) hc (fun _ => B) continuous_const
      let op u w := F u w + ν * dirichletForm data hc u w + τ * inner ℝ (J u) (J w)
      (∃ u, ∀ w, op u w = inner ℝ (S u) (J w)) ∧
      ∃ W, (∀ w, op W w = inner ℝ C (J w)) ∧ (∀ᵐ q ∂data.volume, |J W q| ≤ B/τ) ∧
        ∀ u, (∀ w, op u w = inner ℝ (S u) (J w)) → ∀ᵐ q ∂data.volume, |J u q| ≤ J W q := by
  intro D
  obtain ⟨hc, unique, inside, solve⟩ :=
    prepared_two_end_first_viscous_solve seed data c b r₁ r₂ rate geom R T hR hT largeR largeT
  refine ⟨hc, unique, inside, ?_⟩
  intro n hn Z hz
  obtain ⟨⟨z, agree⟩, _, _, actual⟩ := solve n hn Z hz
  obtain ⟨B, hB, bound⟩ := exists_profileSourceWithin_ae_bound data hc D unique inside n hn Z hz
  refine ⟨z, agree, B, hB, ?_⟩
  intro ν hν τ hτ
  obtain ⟨u, _, hu⟩ := actual ν τ hν hτ
  obtain ⟨W, hw, height, bounds⟩ := cut_uniform_source_envelope data hc n hn z z.continuous ν τ B hν hτ hB
  exact ⟨⟨u, hu z agree⟩, W, hw, height, fun f eq => bounds f _ (bound f) eq⟩

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.cut_positive_difference_test
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.cut_weak_comparison
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.cut_uniform_source_envelope
#print axioms JSPPenrose.FixedProfileJet.prepared_first_order_barriers
