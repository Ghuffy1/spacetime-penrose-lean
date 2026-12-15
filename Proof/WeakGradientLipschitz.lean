module
public import WeakGradientLocal

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JSPPenrose.FixedProfileJet
open Filter Set MeasureTheory Metric CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff

/-- Distributional nondivergence equation after subtraction of an arbitrary
constant from each first derivative. The coefficients have diagonal weak
partials `da i k = ∂k (a i k)`. -/
def centeredWeakTraceOn (a da : CoefficientEntries) (z q : SpatialPoint → ℝ) (U : Set SpatialPoint) : Prop :=
  ∀ (t : SpatialPoint → ℝ), ContDiff ℝ (⊤:ℕ∞) t → HasCompactSupport t → tsupport t⊆U →
    ∀ c : SpatialIndex → ℝ, (∫ y, q y*t y) =
      -∑ k, ∑ i, ((∫ y, (partialD i z y-c i)*a i k y*partialD k t y) +
        ∫ y, (partialD i z y-c i)*da i k y*t y)

namespace LocalTestKernel
variable {r L : ℝ} (K : LocalTestKernel r L)

private theorem centered_derivative_constant (k : SpatialIndex) (x : SpatialPoint)
    (a v : SpatialPoint → ℝ) (ha : ContinuousOn a (closedBall x r)) (hv : Continuous v) :
    a x*K.derivativeAvg k v x - K.derivativeAvg k (fun y => (v y-v x)*a y) x =
      K.derivativeAvg k (fun y => (a x-a y)*(v y-v x)) x := by
  let u := fun y => v y-v x
  have hu : Continuous u := hv.sub continuous_const
  have hz := K.derivativeAvg_of_c1 (v:=fun _ => v x) contDiff_const k x
  have hzero : K.derivativeAvg k (fun _ => v x) x=0 := by simpa [avg,partialD] using hz
  have hcenter := K.derivativeAvg_add k u (fun _ => v x) x hu continuous_const
  simp only [u,sub_add_cancel,hzero,add_zero] at hcenter
  rw [hcenter]
  have hi : Integrable (fun y => (v y-v x)*partialD k K.toFun (x-y)) volume := K.derivativeAvg_int k x hu.continuousOn
  have hj : Integrable (fun y => (v y-v x)*a y*partialD k K.toFun (x-y)) volume := K.derivativeAvg_int k x (hu.continuousOn.mul ha)
  dsimp only [derivativeAvg]
  rw [←integral_const_mul,←integral_sub (hi.const_mul (a x)) hj]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by dsimp only [u]; ring)

private theorem bounded_centered_average (x : SpatialPoint) (v d : SpatialPoint → ℝ)
    (hv : Continuous v) (hd : AEStronglyMeasurable d volume) (N e : ℝ) (_hN : 0≤N) (he : 0≤e)
    (hbound : ∀ᵐ y ∂volume, y∈closedBall x r → |d y|≤N)
    (hmod : ∀ y∈closedBall x r, |v y-v x|≤e) :
    |K.avg (fun y => (v y-v x)*d y) x|≤e*N := by
  let p := fun y => K.toFun (x-y)
  have hp : Continuous p := K.smooth.continuous.comp (continuous_const.sub continuous_id)
  have hsup := K.reflected_support x
  have hint : Integrable p volume := hp.integrable_of_hasCompactSupport
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsup)
  have hmass : ∫ y, p y=1 := (integral_sub_left_eq_self K.toFun volume x).trans K.mass
  let g := fun y => (v y-v x)*d y*p y
  have hm : AEStronglyMeasurable g volume :=
    (((hv.sub continuous_const).aestronglyMeasurable.mul hd).mul hp.aestronglyMeasurable)
  have hdom : ∀ᵐ y ∂volume, |g y| ≤ e*N*p y := by
    filter_upwards [hbound] with y hy
    by_cases h : y∈closedBall x r
    · dsimp only [g]
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤p y from K.nonneg _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hmod y h) (hy h) (abs_nonneg _) he) (K.nonneg _)
    · simp [g,show p y=0 from image_eq_zero_of_notMem_tsupport (fun hh => h (hsup hh))]
  have hgi : Integrable g volume := (hint.const_mul (e*N)).mono' hm hdom
  change |∫ y, g y|≤e*N
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono_ae hgi.abs (hint.const_mul _) hdom).trans_eq
  rw [integral_const_mul,hmass,mul_one]

/-- Variable-coefficient commutator for C¹ solutions with Lipschitz
coefficients. The weak source and the weak coefficient derivatives can jump
across a reflecting plane. The right side is the modulus of the first jet
times the uniform kernel derivative cost. -/
theorem lipschitz_trace_commutator
    (a da : CoefficientEntries) (z q : SpatialPoint → ℝ) (x : SpatialPoint)
    {U : Set SpatialPoint} (hsub : closedBall x r⊆U) (hw : centeredWeakTraceOn a da z q U)
    (ha : ∀ i k, ContinuousOn (a i k) (closedBall x r))
    (hda : ∀ i k, AEStronglyMeasurable (da i k) volume) (hz : ContDiff ℝ 1 z)
    (N e : ℝ) (hN : 0≤N) (he : 0≤e)
    (hlip : ∀ y∈closedBall x r, ∀ i k, |a i k x-a i k y|≤N*r)
    (hdb : ∀ i k, ∀ᵐ y ∂volume, y∈closedBall x r → |da i k y|≤N)
    (hmod : ∀ y∈closedBall x r, ∀ i, |partialD i z y-partialD i z x|≤e) :
    |weightedSecondTrace a (K.avg z) x-K.avg q x|≤9*N*(L+1)*e := by
  let t := fun y => K.toFun (x-y)
  let v := fun i => partialD i z
  have hv (i) : Continuous (v i) := (hz.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht : ContDiff ℝ (⊤:ℕ∞) t := K.smooth.comp (contDiff_const.sub contDiff_id)
  have htest := hw t ht (K.compact.comp_homeomorph (Homeomorph.subLeft x))
    ((K.reflected_support x).trans hsub) (fun i => v i x)
  have hp (k) (y) : partialD k t y= -partialD k K.toFun (x-y) :=
    EllipticPdes.Embedding.partialD_comp_sub_left (K.smooth.differentiable (by simp)) k x y
  simp_rw [hp,mul_neg,integral_neg] at htest
  let E := fun i k => K.derivativeAvg k (fun y => (a i k x-a i k y)*(v i y-v i x)) x +
    K.avg (fun y => (v i y-v i x)*da i k y) x
  have hcell (i k) : |E i k|≤N*(L+1)*e := by
    apply (abs_add_le _ _).trans
    have h1 := K.derivative_commutator_bound x k (a i k) (v i) N e hN he (ha i k) (hv i).continuousOn
      (fun y hy => hlip y hy i k) (fun y hy => hmod y hy i)
    have h2 := K.bounded_centered_average x (v i) (da i k) (hv i) (hda i k) N e hN he (hdb i k)
      (fun y hy => hmod y hy i)
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hc (i k) := K.centered_derivative_constant k x (a i k) (v i) (ha i k) (hv i)
  have hEq : weightedSecondTrace a (K.avg z) x-K.avg q x=∑ k : SpatialIndex, ∑ i : SpatialIndex, E i k := by
    change K.avg q x = -∑ k, ∑ i, (-(K.derivativeAvg k (fun y => (v i y-v i x)*a i k y) x) +
      K.avg (fun y => (v i y-v i x)*da i k y) x) at htest
    simp only [weightedSecondTrace,K.hessian_of_avg hz,htest,E,←hc,v,Fin.sum_univ_three]
    ring
  rw [hEq]
  have hrow (k : SpatialIndex) : |∑ i, E i k|≤3*(N*(L+1)*e) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hcell i k)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hrow k)).trans_eq
  simp; ring

end LocalTestKernel
end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.LocalTestKernel.lipschitz_trace_commutator
