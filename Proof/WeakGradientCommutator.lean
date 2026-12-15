module
public import WeakGradientKernels
public import EllipticPdes.Embedding.Morrey

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter Set MeasureTheory Metric CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Convolution
variable {r L : ℝ}

namespace LocalTestKernel
theorem compact (K : LocalTestKernel r L) : HasCompactSupport K.toFun :=
  (isCompact_closedBall (0:SpatialPoint) r).of_isClosed_subset (isClosed_tsupport _) K.support

theorem reflected_support (K : LocalTestKernel r L) (x : SpatialPoint) :
    tsupport (fun y => K.toFun (x-y))⊆closedBall x r := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have hg := K.support (subset_tsupport K.toFun (show x-y∈Function.support K.toFun from hy))
  simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero,norm_sub_rev y x] using hg

theorem reflected_partial_support (K : LocalTestKernel r L) (x : SpatialPoint) (i : SpatialIndex) :
    tsupport (fun y => partialD i K.toFun (x-y))⊆closedBall x r := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have hg := K.support (tsupport_partialD_subset i K.toFun (subset_tsupport (partialD i K.toFun)
    (show x-y∈Function.support (partialD i K.toFun) from hy)))
  simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero,norm_sub_rev y x] using hg

theorem partial_continuous (K : LocalTestKernel r L) (i : SpatialIndex) :
    Continuous (partialD i K.toFun) := (K.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem kernel_product_integrable {v p : SpatialPoint → ℝ} (x : SpatialPoint)
    (hp : Continuous p) (hps : tsupport p⊆closedBall x r) (hv : ContinuousOn v (closedBall x r)) :
    Integrable (fun y => v y*p y) volume := by
  apply integrable_of_tsupport_subset_compact _ (closedBall x r) (isCompact_closedBall _ _)
  · exact hv.mul hp.continuousOn
  · exact (subset_tsupport _).trans (tsupport_mul_subset_right.trans hps)

theorem average_close (K : LocalTestKernel r L) (x : SpatialPoint) (f : SpatialPoint → ℝ)
    (c e : ℝ) (he : 0≤e)
    (hf : ContinuousOn f (closedBall x r)) (h : ∀ y∈closedBall x r, |f y-c|≤e) :
    |(∫ y, f y*K.toFun (x-y))-c|≤e := by
  let q := fun y => K.toFun (x-y)
  have hq : Continuous q := K.smooth.continuous.comp (continuous_const.sub continuous_id)
  have hs := K.reflected_support x
  have mass : ∫ y, q y=1 := (integral_sub_left_eq_self K.toFun volume x).trans K.mass
  have hi := kernel_product_integrable x hq hs hf
  have hir := kernel_product_integrable x hq hs (continuousOn_const (c:=c))
  have hqint : Integrable q := hq.integrable_of_hasCompactSupport
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs)
  have hd : (∫ y, f y*q y)-c=∫ y, (f y-c)*q y := by
    simp_rw [sub_mul,integral_sub hi hir,integral_const_mul,mass,mul_one]
  rw [hd]
  apply abs_integral_le_integral_abs.trans
  calc _ ≤ ∫ y, e*q y := by
         apply integral_mono (kernel_product_integrable x hq hs (hf.sub continuousOn_const)).abs (hqint.const_mul _)
         intro y
         change |(f y-c)*q y|≤e*q y
         by_cases hy : y∈closedBall x r
         · rw [abs_mul,abs_of_nonneg (show 0≤q y from K.nonneg _)]
           exact mul_le_mul_of_nonneg_right (h y hy) (K.nonneg _)
         · rw [show q y=0 from image_eq_zero_of_notMem_tsupport (fun hh => hy (hs hh))]; simp
       _ = e := by rw [integral_const_mul,mass,mul_one]

/-- The error after subtracting the tangent plane has a factor r from the
coefficient difference and the oscillation of the continuous first derivative. -/
theorem derivative_commutator_bound (K : LocalTestKernel r L) (x : SpatialPoint) (i : SpatialIndex)
    (a v : SpatialPoint → ℝ) (N d : ℝ) (hN : 0≤N) (hd : 0≤d)
    (ha : ContinuousOn a (closedBall x r)) (hv : ContinuousOn v (closedBall x r))
    (hax : ∀ y∈closedBall x r, |a x-a y|≤N*r)
    (hvx : ∀ y∈closedBall x r, |v y-v x|≤d) :
    |∫ y, (a x-a y)*(v y-v x)*partialD i K.toFun (x-y)|≤N*d*L := by
  let q := fun y => partialD i K.toFun (x-y)
  have hq : Continuous q := (K.partial_continuous i).comp (continuous_const.sub continuous_id)
  have hqs := K.reflected_partial_support x i
  have hm := kernel_product_integrable x hq hqs (((continuousOn_const (c:=a x)).sub ha).mul (hv.sub (continuousOn_const (c:=v x))))
  have hqint : Integrable q := hq.integrable_of_hasCompactSupport ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hqs)
  apply abs_integral_le_integral_abs.trans
  calc _ ≤ ∫ y, (N*r*d)*|q y| := by
         apply integral_mono hm.abs (hqint.abs.const_mul _)
         intro y
         change |(a x-a y)*(v y-v x)*q y|≤N*r*d*|q y|
         by_cases hy : y∈closedBall x r
         · simp only [abs_mul]
           exact mul_le_mul_of_nonneg_right (mul_le_mul (hax y hy) (hvx y hy) (abs_nonneg _) ((abs_nonneg _).trans (hax y hy))) (abs_nonneg _)
         · rw [show q y=0 from image_eq_zero_of_notMem_tsupport (fun hh => hy (hqs hh))]; simp
       _ = (N*d)*(r*(∫ y, |partialD i K.toFun y|)) := by
         rw [integral_const_mul, show (∫ y, |q y|) = ∫ y, |partialD i K.toFun y| from integral_sub_left_eq_self (fun y => |partialD i K.toFun y|) volume x]
         ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (K.derivativeCost i) (mul_nonneg hN hd)
end LocalTestKernel
end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.LocalTestKernel.derivative_commutator_bound

