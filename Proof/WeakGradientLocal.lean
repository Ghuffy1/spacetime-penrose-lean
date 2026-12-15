module
public import WeakGradientApproximation

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric MeasureTheory CompactFlatHessian FixedAxisFreezing
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff

theorem kernelWeakEquation_local_congr
    {a a' : CoefficientEntries} {b b' : FluxEntries} {z z' s : SpatialPoint → ℝ}
    {U V : Set SpatialPoint} (hh : V ⊆ U) (hw : kernelWeakEquation a b z s U)
    (ha : ∀ x∈V, ∀ i k, a' i k x=a i k x) (hb : ∀ x∈V, ∀ k, b' k x=b k x)
    (hz : ∀ x∈V, z'=ᶠ[𝓝 x] z) : kernelWeakEquation a' b' z' s V := by
  intro t ht hc hsup
  apply Eq.trans _ (hw t ht hc (hsup.trans hh))
  apply Finset.sum_congr rfl
  intro k _
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x∈V
  · simp only [ha x hx,hb x hx,partialD,(hz x hx).fderiv_eq]
  · have hi : partialD k t x=0 := by
      by_contra h
      exact hx (hsup (tsupport_partialD_subset k t (subset_tsupport (partialD k t) h)))
    simp [hi]

/-- The compact regularization only uses the coefficients and scalar balance
on the open chart. No continuation of a weak solution is assumed. -/
theorem local_smooth_approximation_of_weak_equation
    (a : CoefficientEntries) (b : FluxEntries) (z s : SpatialPoint → ℝ)
    (center : SpatialPoint) (R : ℝ) (hR : 0<R) {U : Set SpatialPoint} (hU : IsOpen U)
    (hsub : closedBall center (8*R)⊆U) (hw : kernelWeakEquation a b z s U)
    (ha : ∀ i k, ContDiffOn ℝ 1 (a i k) U) (hb : ∀ k, ContDiffOn ℝ 1 (b k) U)
    (hz : ContDiffOn ℝ 1 z U) (hs : ContinuousOn s U) (ε : ℝ) (hε : 0<ε) :
    ∃ u : SpatialPoint → ℝ, ContDiff ℝ (⊤:ℕ∞) u ∧ ∀ x∈closedBall center R,
      |u x-z x|≤ε ∧ (∀ i, |partialD i u x-partialD i z x|≤ε) ∧
      |weightedSecondTrace a u x-weakSecondLoad a b z s x|≤ε := by
  let B := closedBall center (4*R)
  have hB : B⊆U := (closedBall_subset_closedBall (by linarith only [hR])).trans hsub
  have hext (v : SpatialPoint → ℝ) (hv : ContDiffOn ℝ 1 v U) :
      ∃ w : SpatialPoint → ℝ, ContDiff ℝ 1 w ∧ ∀ x∈B, w=ᶠ[𝓝 x] v := by
    apply extend_on_inner_chart_ball v U center (4*R) (by positivity) hU hv
    simpa only [show 2*(4*R)=8*R by ring] using hsub
  choose ae hae pea using fun i k => hext (a i k) (ha i k)
  choose be hbe peb using fun k => hext (b k) (hb k)
  obtain ⟨ze,hze,pez⟩ := hext z hz
  have hwe := kernelWeakEquation_local_congr (a':=ae) (b':=be) hB hw
    (fun x hx i k => (pea i k x hx).self_of_nhds) (fun x hx k => (peb k x hx).self_of_nhds) pez
  have hB₂ : closedBall center (2*R)⊆B := closedBall_subset_closedBall (by linarith)
  obtain ⟨u,hu,hest⟩ := compact_smooth_approximation_of_weak_equation ae be ze s center R hR hB₂ hwe
    hae hbe hze (hs.mono (hB₂.trans hB)) ε hε
  refine ⟨u,hu,?_⟩
  intro x hx
  have hxB : x∈B := closedBall_subset_closedBall (by linarith only [hR]) hx
  have hpa (i k) : partialD k (ae i k) x=partialD k (a i k) x := by
    simp only [partialD,(pea i k x hxB).fderiv_eq]
  have hpb (k) : partialD k (be k) x=partialD k (b k) x := by
    simp only [partialD,(peb k x hxB).fderiv_eq]
  have hpz (i) : partialD i ze x=partialD i z x := by simp only [partialD,(pez x hxB).fderiv_eq]
  simpa only [(pez x hxB).self_of_nhds,hpz,weightedSecondTrace,weakSecondLoad,
    fun i k => (pea i k x hxB).self_of_nhds,hpa,hpb] using hest x hx

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.local_smooth_approximation_of_weak_equation
