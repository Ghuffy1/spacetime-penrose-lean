module
public import WeakGradientIdentity

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric MeasureTheory Finset CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Convolution

abbrev CoefficientEntries := SpatialIndex → SpatialIndex → SpatialPoint → ℝ
abbrev FluxEntries := SpatialIndex → SpatialPoint → ℝ

def weightedSecondTrace (a : CoefficientEntries) (u : SpatialPoint → ℝ) (x : SpatialPoint) : ℝ :=
  ∑ k, ∑ i, a i k x * partialD k (partialD i u) x

def weakSecondLoad (a : CoefficientEntries) (b : FluxEntries) (z s : SpatialPoint → ℝ) (x : SpatialPoint) : ℝ :=
  s x - ∑ k, ((∑ i, partialD i z x * partialD k (a i k) x)+partialD k (b k) x)

def kernelWeakEquation (a : CoefficientEntries) (b : FluxEntries) (z s : SpatialPoint → ℝ) (U : Set SpatialPoint) : Prop :=
  ∀ t : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) t → HasCompactSupport t → tsupport t⊆U →
    (∑ k, ∫ y, ((∑ i, a i k y*partialD i z y)+b k y)*partialD k t y) =
      -∫ y, s y*t y

namespace LocalTestKernel
variable {r L : ℝ} (K : LocalTestKernel r L)

theorem test_original_equation (a : CoefficientEntries) (b : FluxEntries) (z s : SpatialPoint → ℝ)
    {U : Set SpatialPoint} (hw : kernelWeakEquation a b z s U) (x : SpatialPoint) (hsub : closedBall x r⊆U)
    (ha : ∀ i k, Continuous (a i k)) (hb : ∀ k, Continuous (b k)) (hz : ContDiff ℝ 1 z) :
    (∑ k, ((∑ i, K.derivativeAvg k (fun y => a i k y*partialD i z y) x)+K.derivativeAvg k (b k) x)) = K.avg s x := by
  let t := fun y => K.toFun (x-y)
  have ht : ContDiff ℝ (⊤:ℕ∞) t := K.smooth.comp (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport t := K.compact.comp_homeomorph (Homeomorph.subLeft x)
  have he := hw t ht hc ((K.reflected_support x).trans hsub)
  have hpart (k) (y) : partialD k t y = -partialD k K.toFun (x-y) :=
    EllipticPdes.Embedding.partialD_comp_sub_left (K.smooth.differentiable (by simp)) k x y
  simp_rw [hpart,mul_neg,integral_neg] at he
  rw [Finset.sum_neg_distrib,neg_inj] at he
  change (∑ k, K.derivativeAvg k (fun y => (∑ i, a i k y*partialD i z y)+b k y) x) = K.avg s x at he
  have hv (i) : Continuous (partialD i z) := (hz.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hL (k) := K.derivativeAvg_add k (fun y => ∑ i, a i k y*partialD i z y) (b k) x
    (continuous_finsetSum _ fun i _ => (ha i k).mul (hv i)) (hb k)
  simp_rw [hL,K.derivativeAvg_sum Finset.univ _ (fun i y => a i _ y*partialD i z y) x
    (fun i _ => (ha i _).mul (hv i))] at he
  exact he

/-- A C¹ solution of the distributional divergence equation has smooth
regularizations whose nondivergence trace error is controlled by local moduli.
No Hessian of z appears on the right. -/
theorem trace_approximation_error
    (a : CoefficientEntries) (b : FluxEntries) (z s : SpatialPoint → ℝ) (x : SpatialPoint)
    {U : Set SpatialPoint} (hsub : closedBall x r⊆U) (hw : kernelWeakEquation a b z s U)
    (ha : ∀ i k, ContDiff ℝ 1 (a i k)) (hb : ∀ k, ContDiff ℝ 1 (b k))
    (hz : ContDiff ℝ 1 z) (hs : ContinuousOn s (closedBall x r))
    (N V e : ℝ) (hN : 0≤N) (hV : 0≤V) (he : 0≤e)
    (hv : ∀ i, |partialD i z x|≤V)
    (hlip : ∀ y∈closedBall x r, ∀ i k, |a i k x-a i k y|≤N*r)
    (hmod : ∀ y∈closedBall x r, |s y-s x|≤e ∧
      (∀ i, |partialD i z y-partialD i z x|≤e) ∧
      (∀ i k, |partialD k (a i k) y-partialD k (a i k) x|≤e) ∧
      (∀ k, |partialD k (b k) y-partialD k (b k) x|≤e)) :
    |weightedSecondTrace a (K.avg z) x - weakSecondLoad a b z s x| ≤
      (9*(N*L+V)+4)*e := by
  let v := fun i => partialD i z
  have hvc (i) : Continuous (v i) := (hz.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have htest := K.test_original_equation a b z s hw x hsub (fun i k => (ha i k).continuous) (fun k => (hb k).continuous) hz
  let E := fun i k => a i k x*partialD k (partialD i (K.avg z)) x - K.derivativeAvg k (fun y => a i k y*v i y) x +
    v i x*partialD k (a i k) x
  have hE (i k : SpatialIndex) : |E i k|≤(N*L+V)*e := by
    have hc := K.derivative_commutator_bound x k (a i k) (v i) N e hN he
      (ha i k).continuous.continuousOn (hvc i).continuousOn
      (fun y hy => hlip y hy i k) (fun y hy => (hmod y hy).2.1 i)
    have hm := K.average_close x (partialD k (a i k)) ((partialD k (a i k)) x) e he
      (((ha i k).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      (fun y hy => (hmod y hy).2.2.1 i k)
    have hc' := K.centered_product_identity k (a i k) (v i) x (ha i k) (hvc i)
    have heq : E i k=K.derivativeAvg k (fun y => (a i k x-a i k y)*(v i y-v i x)) x
        + v i x*((partialD k (a i k)) x-K.avg (partialD k (a i k)) x) := by
      rw [←hc']
      dsimp only [E]
      rw [K.hessian_of_avg hz i k x]; dsimp only [v]; ring
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_sub_comm (partialD k (a i k) x)]
    exact (add_le_add hc (mul_le_mul (hv i) hm (abs_nonneg _) hV)).trans_eq (by ring)
  let F := fun k => partialD k (b k) x-K.derivativeAvg k (b k) x
  have hF (k : SpatialIndex) : |F k|≤e := by
    rw [show F k = partialD k (b k) x-K.avg (partialD k (b k)) x from congrArg (fun v => _-v) (K.derivativeAvg_of_c1 (hb k) k x),abs_sub_comm]
    exact K.average_close x _ _ e he (((hb k).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      (fun y hy => (hmod y hy).2.2.2 k)
  have hS := K.average_close x s (s x) e he hs (fun y hy => (hmod y hy).1)
  have hsumE : |∑ k : SpatialIndex, ∑ i : SpatialIndex, E i k| ≤ 9*((N*L+V)*e) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h1 (k : SpatialIndex) : |∑ i, E i k| ≤ 3*((N*L+V)*e) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hE i k)
    apply (Finset.sum_le_sum (s:=Finset.univ) fun k _ => h1 k).trans_eq
    simp; ring
  have hsumF : |∑ k, F k| ≤ 3*e := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hF k)
  have heq : weightedSecondTrace a (K.avg z) x-weakSecondLoad a b z s x =
      (∑ k : SpatialIndex, ∑ i : SpatialIndex, E i k)+(∑ k, F k)+(K.avg s x-s x) := by
    dsimp only [weightedSecondTrace,weakSecondLoad,E,F,v]
    simp only [Fin.sum_univ_three] at htest ⊢
    linarith only [htest]
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hsumE hsumF)) hS).trans_eq (by ring))
end LocalTestKernel
end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.LocalTestKernel.trace_approximation_error

