module
public import WeakGradientReflectedApprox
public import JSPPenrose.ReflectedTangentialCoefficient
import all WeakGradientApproximation

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter Set MeasureTheory Metric NeumannReflection CompactFlatHessian
open EllipticPdes.Sobolev
open scoped Topology ContDiff NNReal

/-- A C¹ positive-side coefficient with matching interface values keeps a
Lipschitz bound under its prescribed even or odd reflection on the whole ball. -/
theorem signed_entry_on_ball (normal : SpatialIndex) (center : SpatialPoint) (hc : center normal=0)
    (r σ : ℝ) (hr : 0≤r) (hσ : σ=1 ∨ σ=-1) (f : SpatialPoint → ℝ)
    (hf : ContDiffOn ℝ 1 f (closedBall center r ∩ {x | 0≤x normal}))
    (hface : ∀ x∈closedBall center r, x normal=0 → f x=σ*f x) :
    ∃ C : ℝ≥0, LipschitzOnWith C (signedExtension normal σ f) (closedBall center r) := by
  let B := closedBall center r
  let H := B ∩ {x | 0≤x normal}
  let π := upperHalfBallProjection normal center r hr
  have hcl : IsCompact H := (isCompact_closedBall center r).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hcv : Convex ℝ H := (convex_closedBall center r).inter
    ((convex_Ici (0:ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)
  obtain ⟨C,hl⟩ := hf.exists_lipschitzOnWith one_ne_zero hcv hcl
  have hπ (x) : π x∈H := upperHalfBallProjection_mem normal center hc r hr x
  have hext : LipschitzWith C (f ∘ π) := by
    have hh := hl.comp (upperHalfBallProjection_lipschitzWith normal center r hr).lipschitzOnWith
      (s:=univ) (fun x _ => hπ x)
    simpa only [π,mul_one] using lipschitzOnWith_univ.mp hh
  have htrace (hs : σ=-1) (x : SpatialPoint) (hx : x normal=0) : (f∘π) x=0 := by
    have h := hface (π x) (hπ x).1 (upperHalfBallProjection_normal_zero normal center hc r hr hx)
    simp only [hs,neg_one_mul] at h
    dsimp only [Function.comp_apply]; linarith
  have hg := signedExtension_lipschitzWith normal σ hσ hext htrace
  have heq (x) (hx : x∈B) : signedExtension normal σ (f∘π) x=signedExtension normal σ f x := by
    have fix (y) (hy : y∈B) (hn : 0≤y normal) : π y=y := upperHalfBallProjection_eq_self normal center r hr ⟨hy,hn⟩
    by_cases hn : 0≤x normal
    · simp only [signedExtension_of_nonneg normal σ _ hn,Function.comp_apply,fix x hx hn]
    · have hh : reflection normal x∈B := by simpa only [B,mem_closedBall,reflection_dist_center normal center hc] using hx
      have hp : 0≤reflection normal x normal := by rw [reflection_apply_normal]; linarith
      simp only [signedExtension_of_neg normal σ _ (lt_of_not_ge hn),Function.comp_apply,fix _ hh hp]
  refine ⟨C,?_⟩
  intro x hx y hy
  simpa only [heq x hx,heq y hy] using hg x y

/-- All reflected matrix entries and their diagonal partial derivatives share
one individual Lipschitz and magnitude bound on a face-centered closed ball.
The reflected derivatives may jump and are measurable. -/
theorem reflected_entries_commutator_budgets
    (normal : SpatialIndex) (center : SpatialPoint) (hc : center normal=0) (r : ℝ) (hr : 0≤r)
    (a : CoefficientEntries) (σ : SpatialIndex → SpatialIndex → ℝ)
    (hσ : ∀ i k, σ i k=1 ∨ σ i k=-1) (ha : ∀ i k, ContDiff ℝ 1 (a i k))
    (hface : ∀ x∈closedBall center r, x normal=0 → ∀ i k, a i k x = σ i k*a i k x) :
    let A : CoefficientEntries := fun i k => signedExtension normal (σ i k) (a i k)
    let da : CoefficientEntries := fun i k => signedExtension normal (σ i k*reflectionSign normal k) (partialD k (a i k))
    ∃ N≥(0:ℝ), (∀ i k, ContinuousOn (A i k) (closedBall center r)) ∧
      (∀ i k, AEStronglyMeasurable (da i k) volume) ∧
      (∀ x∈closedBall center r, ∀ y∈closedBall center r, ∀ i k, |A i k x-A i k y|≤N*dist x y) ∧
      (∀ i k, ∀ᵐ y ∂volume, y∈closedBall center r → |da i k y|≤N) := by
  classical
  intro A da
  choose C hC using fun (p : SpatialIndex × SpatialIndex) => signed_entry_on_ball normal center hc r (σ p.1 p.2) hr
    (hσ p.1 p.2) (a p.1 p.2) (ha p.1 p.2).contDiffOn (fun x hx h => hface x hx h p.1 p.2)
  have dp (i k) : Continuous (partialD k (a i k)) := ((ha i k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨V,hV,hv⟩ := common_compact_bound (fun p : SpatialIndex × SpatialIndex => partialD p.2 (a p.1 p.2))
    (isCompact_closedBall center r) (fun p => (dp p.1 p.2).continuousOn)
  let L := ∑ p, (C p : ℝ)
  have hL : 0≤L := Finset.sum_nonneg (fun i _ => (C i).coe_nonneg)
  have hCL (i k) : (C (i,k):ℝ)≤L := Finset.single_le_sum (fun p _ => (C p).coe_nonneg) (Finset.mem_univ (i,k))
  refine ⟨max L V,le_max_of_le_left hL,fun i k => (hC (i,k)).continuousOn,?_,?_,?_⟩
  · intro i k
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
      (dp i k).measurable (measurable_const.mul ((dp i k).measurable.comp (reflection normal).continuous.measurable))
  · intro x hx y hy i k
    exact ((hC (i,k)).dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right ((hCL i k).trans (le_max_left _ _)) dist_nonneg)
  · intro i k
    apply ae_of_all
    intro y hy
    apply le_trans _ (le_max_right _ _)
    by_cases hn : 0≤y normal
    · simpa only [da,signedExtension_of_nonneg normal _ _ hn,Real.norm_eq_abs] using hv (i,k) y hy
    · have hh : reflection normal y∈closedBall center r := by simpa only [mem_closedBall,reflection_dist_center normal center hc] using hy
      have hs : |σ i k|=1 := by rcases hσ i k with h|h <;> rw [h] <;> norm_num
      simpa only [da,signedExtension_of_neg normal _ _ (lt_of_not_ge hn),abs_mul,hs,abs_reflectionSign,one_mul,
        Real.norm_eq_abs] using (hv (i,k) (reflection normal y) hh)

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.reflected_entries_commutator_budgets
