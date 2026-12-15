module
public import WeakGradientEvenKernel
import all WeakGradientApproximation

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric MeasureTheory NeumannReflection CompactFlatHessian
open EllipticPdes.Sobolev
open scoped Topology ContDiff

/-- Compact-uniform approximation, with a prescribed upper bound for the
reflection-invariant smoothing radius. The load can be discontinuous. -/
theorem compact_reflected_weak_trace_approximation
    (normal : SpatialIndex) (a da : CoefficientEntries) (z q : SpatialPoint → ℝ)
    (center : SpatialPoint) (R : ℝ) (hR : 0<R) {U : Set SpatialPoint}
    (hsub : closedBall center (2*R)⊆U) (hw : centeredWeakTraceOn a da z q U)
    (ha : ∀ i k, ContinuousOn (a i k) (closedBall center (2*R)))
    (hda : ∀ i k, AEStronglyMeasurable (da i k) volume) (hz : ContDiff ℝ 1 z)
    (N : ℝ) (hN : 0≤N)
    (hlip : ∀ x∈closedBall center (2*R), ∀ y∈closedBall center (2*R), ∀ i k, |a i k x-a i k y|≤N*dist x y)
    (hdb : ∀ i k, ∀ᵐ y ∂volume, y∈closedBall center (2*R) → |da i k y|≤N)
    (δ ε : ℝ) (hδ : 0<δ) (hε : 0<ε) :
    ∃ r>0, r<δ ∧ ∃ L≥(0:ℝ), ∃ K : LocalTestKernel r L,
      (∀ y, K.toFun (reflection normal y)=K.toFun y) ∧
      ∀ x∈closedBall center R, |K.avg z x-z x|≤ε ∧
        (∀ i, |partialD i (K.avg z) x-partialD i z x|≤ε) ∧
        |weightedSecondTrace a (K.avg z) x-K.avg q x|≤ε := by
  let B := closedBall center (2*R)
  obtain ⟨L,hL,kernels⟩ := exists_reflection_invariant_test_kernel normal
  let C := 9*N*(L+1)+1
  have hC : 1≤C := by dsimp [C]; nlinarith only [mul_nonneg hN hL,hN]
  let e := ε/C
  have he : 0<e := div_pos hε (by linarith)
  have heε : e≤ε := div_le_self hε.le hC
  let g : Unit⊕SpatialIndex → SpatialPoint → ℝ | .inl _ => z | .inr i => partialD i z
  have hv (i : SpatialIndex) : Continuous (partialD i z) := (hz.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg (j) : ContinuousOn (g j) B := by
    rcases j with _ | i
    · exact hz.continuous.continuousOn
    · exact (hv i).continuousOn
  obtain ⟨d,hd,hmod⟩ := common_compact_radius g (isCompact_closedBall center (2*R)) hg e he
  let r := min (min d δ) R/2
  have hpos := lt_min (lt_min hd hδ) hR
  have hr : 0<r := half_pos hpos
  have hr' : r<min (min d δ) R := half_lt_self hpos
  have hrR := hr'.trans_le (min_le_right _ _)
  have hrd := hr'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrδ := hr'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨K,hK⟩ := kernels r hr
  refine ⟨r,hr,hrδ,L,hL,K,hK,?_⟩
  intro x hx
  have hxB : x∈B := closedBall_subset_closedBall (by linarith only [hR]) hx
  have hB : closedBall x r⊆B := by
    apply closedBall_subset_closedBall'
    have hh := mem_closedBall.mp hx
    linarith
  have hm (j) (y) (hy : y∈closedBall x r) := hmod j x hxB y (hB hy) ((mem_closedBall.mp hy).trans_lt hrd)
  refine ⟨(K.average_close x z (z x) e he.le hz.continuous.continuousOn (hm (.inl ()))).trans heε,?_,?_⟩
  · intro i
    rw [K.partial_on_value hz]
    exact (K.average_close x _ _ e he.le (hv i).continuousOn (hm (.inr i))).trans heε
  · apply (K.lipschitz_trace_commutator a da z q x (hB.trans hsub) hw (fun i k => (ha i k).mono hB)
      hda hz N e hN he.le (fun y hy i k => (hlip x hxB y (hB hy) i k).trans
        (mul_le_mul_of_nonneg_left (by simpa only [dist_comm x y] using mem_closedBall.mp hy) hN))
      (fun i k => (hdb i k).mono (fun y hy hh => hy (hB hh))) (fun y hy i => hm (.inr i) y hy)).trans
    calc 9*N*(L+1)*e ≤ C*e := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) he.le
         _ = ε := by dsimp [e]; field_simp [(by linarith only [hC] : C≠0)]

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.compact_reflected_weak_trace_approximation
