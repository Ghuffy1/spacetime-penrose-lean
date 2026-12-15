module
public import WeakGradientTrace

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric MeasureTheory Finset CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Convolution

private theorem common_compact_radius {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → SpatialPoint → ℝ) {Q : Set SpatialPoint} (hQ : IsCompact Q)
    (hg : ∀ i, ContinuousOn (g i) Q) (e : ℝ) (he : 0<e) :
    ∃ d>0, ∀ i, ∀ x∈Q, ∀ y∈Q, dist y x<d → |g i y-g i x|≤e := by
  classical
  choose ds hds hd using fun i => Metric.uniformContinuousOn_iff.mp
    (hQ.uniformContinuousOn_of_continuous (hg i)) e he
  refine ⟨Finset.univ.inf' Finset.univ_nonempty ds,(Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => hds i),?_⟩
  intro i x hx y hy hyx
  have h := hd i y hy x hx (hyx.trans_le (Finset.inf'_le ds (Finset.mem_univ i)))
  simpa only [Real.dist_eq] using h.le

private theorem common_compact_bound {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (g : ι → SpatialPoint → E) {Q : Set SpatialPoint} (hQ : IsCompact Q)
    (hg : ∀ i, ContinuousOn (g i) Q) :
    ∃ N≥(0:ℝ), ∀ i, ∀ x∈Q, ‖g i x‖≤N := by
  classical
  choose b hb using fun i => hQ.exists_bound_of_continuousOn (hg i)
  refine ⟨∑ i, max 0 (b i),Finset.sum_nonneg (fun i _ => le_max_left _ _),?_⟩
  intro i x hx
  exact ((hb i x hx).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (b j)) (Finset.mem_univ i))

/-- Each C¹ weak solution admits a smooth approximation on a strictly smaller
ball in value, first derivatives, and the weighted nondivergence equation.
The smoothing radius may be chosen separately for every solution. -/
theorem compact_smooth_approximation_of_weak_equation
    (a : CoefficientEntries) (b : FluxEntries) (z s : SpatialPoint → ℝ)
    (center : SpatialPoint) (R : ℝ) (hR : 0<R)
    {U : Set SpatialPoint} (hsub : closedBall center (2*R)⊆U)
    (hw : kernelWeakEquation a b z s U)
    (ha : ∀ i k, ContDiff ℝ 1 (a i k)) (hb : ∀ k, ContDiff ℝ 1 (b k))
    (hz : ContDiff ℝ 1 z) (hs : ContinuousOn s (closedBall center (2*R)))
    (ε : ℝ) (hε : 0<ε) :
    ∃ u : SpatialPoint → ℝ, ContDiff ℝ (⊤:ℕ∞) u ∧ ∀ x∈closedBall center R,
      |u x-z x|≤ε ∧ (∀ i, |partialD i u x-partialD i z x|≤ε) ∧
      |weightedSecondTrace a u x-weakSecondLoad a b z s x|≤ε := by
  classical
  let Q := closedBall center (2*R)
  have hQ : IsCompact Q := isCompact_closedBall ..
  have hz' (i : SpatialIndex) : Continuous (partialD i z) :=
    (hz.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨L,hL,kernels⟩ := exists_scaled_test_kernel
  obtain ⟨V,hV,hv⟩ := common_compact_bound (fun i => partialD i z) hQ
    (fun i => (hz' i).continuousOn)
  obtain ⟨N,hN,hn⟩ := common_compact_bound
    (fun p : SpatialIndex × SpatialIndex => fderiv ℝ (a p.1 p.2)) hQ
    (fun p => ((ha p.1 p.2).continuous_fderiv one_ne_zero).continuousOn)
  let D := 9*(N*L+V)+4
  have hD : 1≤D := by dsimp [D]; nlinarith only [mul_nonneg hN hL,hV]
  let e := ε/D
  have he : 0<e := div_pos hε (by linarith)
  have heε : e≤ε := div_le_self hε.le hD
  let g : (Unit ⊕ Unit ⊕ SpatialIndex ⊕ SpatialIndex ⊕ (SpatialIndex × SpatialIndex)) → SpatialPoint → ℝ
    | .inl _ => z
    | .inr (.inl _) => s
    | .inr (.inr (.inl i)) => partialD i z
    | .inr (.inr (.inr (.inl k))) => partialD k (b k)
    | .inr (.inr (.inr (.inr p))) => partialD p.2 (a p.1 p.2)
  have hg (j) : ContinuousOn (g j) Q := by
    rcases j with _ | (_ | (i | (k | p)))
    · exact hz.continuous.continuousOn
    · exact hs
    · exact (hz' i).continuousOn
    · exact (((hb k).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    · exact (((ha p.1 p.2).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  obtain ⟨d,hd,modulus⟩ := common_compact_radius g hQ hg e he
  let r := min R d/2
  have hr : 0<r := half_pos (lt_min hR hd)
  have hrR : r≤R := (half_le_self (lt_min hR hd).le).trans (min_le_left _ _)
  have hrd : r<d := (half_lt_self (lt_min hR hd)).trans_le (min_le_right _ _)
  obtain ⟨K⟩ := kernels r hr
  refine ⟨K.avg z,K.smooth_avg hz.continuous,?_⟩
  intro x hx
  have hxQ : x∈Q := closedBall_subset_closedBall (by linarith only [hR]) hx
  have hB : closedBall x r⊆Q := by
    apply closedBall_subset_closedBall'
    have hxc := mem_closedBall.mp hx
    linarith
  have m (j) (y) (hy : y∈closedBall x r) := modulus j x hxQ y (hB hy) ((mem_closedBall.mp hy).trans_lt hrd)
  refine ⟨(K.average_close x z (z x) e he.le hz.continuous.continuousOn (m (.inl ()))).trans heε,?_,?_⟩
  · intro i
    rw [K.partial_on_value hz]
    exact (K.average_close x _ _ e he.le (hz' i).continuousOn (m (.inr (.inr (.inl i))))).trans heε
  · apply (K.trace_approximation_error a b z s x (hB.trans hsub) hw ha hb hz (hs.mono hB)
      N V e hN hV he.le (fun i => hv i x hxQ) ?_ ?_).trans_eq
    · change D*(ε/D)=ε
      field_simp [(by linarith only [hD] : D≠0)]
    · intro y hy i k
      have h := (convex_closedBall center (2*R)).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=a i k)
        (fun t _ => (ha i k).differentiable one_ne_zero t) (hn (i,k)) (hB hy) hxQ
      exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [←dist_eq_norm,dist_comm x y] using mem_closedBall.mp hy) hN)
    · intro y hy
      exact ⟨m (.inr (.inl ())) y hy,fun i => m (.inr (.inr (.inl i))) y hy,
        fun i k => m (.inr (.inr (.inr (.inr (i,k))))) y hy,
        fun k => m (.inr (.inr (.inr (.inl k)))) y hy⟩

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.compact_smooth_approximation_of_weak_equation
