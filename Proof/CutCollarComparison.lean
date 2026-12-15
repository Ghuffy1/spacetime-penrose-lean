import CutWeakComparison

/-! Localize comparison by the positive-part test. Only the sources on
the collar need to be ordered if the values are ordered away from it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1
open MeasureTheory Filter Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance collarCmpMeas : MeasurableSpace M := borel M
local instance collarCmpBorel : BorelSpace M := ⟨rfl⟩

theorem cut_collar_comparison (data : SmoothInitialData M) {Ω : Set M} (hc : IsCompact (closure Ω))
    (n : ℝ) (hn : 0 < n) (Z : M → ℝ) (hZ : Continuous Z)
    (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : 0 < τ) (u v : IntrinsicH1 data Ω hc)
    (S : Set M) (f g : Lp ℝ 2 data.volume) :
    let J := valueMap data hc
    let F := profileFluxFunctional data hc n hn Z hZ
    let D := dirichletForm data hc
    let op a t := F a t + ν * D a t + τ * inner ℝ (J a) (J t)
    (∀ w : EnergyGenerator data Ω hc, op u w = inner ℝ f (J w)) →
    (∀ w : EnergyGenerator data Ω hc, op v w = inner ℝ g (J w)) →
    (∀ᵐ x ∂data.volume, x ∈ S → f x ≤ g x) →
    (∀ᵐ x ∂data.volume, x ∉ S → J u x ≤ J v x) →
      ∀ᵐ x ∂data.volume, J u x ≤ J v x := by
  intro J F D op eqU eqV source away
  have extend (a : IntrinsicH1 data Ω hc) (h : Lp ℝ 2 data.volume)
      (onGen : ∀ w : EnergyGenerator data Ω hc, op a w = inner ℝ h (J w))
      (t : IntrinsicH1 data Ω hc) : op a t = inner ℝ h (J t) := by
    refine UniformSpace.Completion.induction_on t ?_ onGen
    exact isClosed_eq (((F a).continuous.add (continuous_const.mul (D a).continuous)).add
      (continuous_const.mul (continuous_const.inner J.continuous))) (continuous_const.inner J.continuous)
  obtain ⟨t,rep,monoF,monoD⟩ := cut_positive_difference_test data hc n hn Z hZ u v
  change (J t : M → ℝ) =ᵐ[data.volume] (fun x => max (J u x - J v x) 0) at rep
  have work : inner ℝ (f-g) (J t) ≤ 0 := by
    rw [L2.inner_def]
    apply integral_nonpos_of_ae
    filter_upwards [rep, source, away, Lp.coeFn_sub f g] with x ht hs ha hfg
    rw [Real.inner_apply, hfg, Pi.sub_apply, ht]
    by_cases hx : x ∈ S
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hs hx)) (le_max_right _ _)
    · simp only [max_eq_right (sub_nonpos.mpr (ha hx)),mul_zero,Pi.zero_apply,le_refl]
  have normId : inner ℝ (J u - J v) (J t) = ‖J t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [rep, Lp.coeFn_sub (J u) (J v)] with x ht hsub
    rw [Real.inner_apply, Real.inner_apply, ht, hsub, Pi.sub_apply]
    rcases le_total 0 (J u x-J v x) with pos | neg
    · rw [max_eq_left pos]
    · rw [max_eq_right neg]
      ring
  rw [inner_sub_left] at work normId
  rw [←extend u f eqU t, ←extend v g eqV t] at work
  change 0 ≤ F u t - F v t at monoF
  change 0 ≤ D (u-v) t at monoD
  rw [map_sub, sub_apply] at monoD
  dsimp only [op] at work
  have bound : τ * ‖J t‖ ^ 2 ≤ 0 := by
    have weighted := congrArg (fun z : ℝ => τ * z) normId
    simp only [mul_sub] at weighted
    linarith only [work,monoF,mul_nonneg hν monoD,weighted]
  have vanishes : ‖J t‖ = 0 := by
    by_contra h
    exact (not_lt_of_ge bound) (mul_pos hτ (sq_pos_of_ne_zero h))
  have off := Lp.eq_zero_iff_ae_eq_zero.mp (norm_eq_zero.mp vanishes)
  filter_upwards [rep, off] with x ht hz
  change J t x = 0 at hz
  exact sub_nonpos.mp ((le_max_left _ _).trans (ht.symm.trans hz).le)

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.cut_collar_comparison
