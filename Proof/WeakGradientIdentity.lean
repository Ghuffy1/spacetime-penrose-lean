module
public import WeakGradientCommutator
public import EllipticPdes.Regularity.CoeffBridge

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet.LocalTestKernel
open Filter Set MeasureTheory Metric CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Convolution
variable {r L : ℝ} (K : LocalTestKernel r L)

/-- Convolution against the kernel and against its i-th derivative. -/
def avg (v : SpatialPoint → ℝ) (x : SpatialPoint) := ∫ y, v y*K.toFun (x-y)
def derivativeAvg (i : SpatialIndex) (v : SpatialPoint → ℝ) (x : SpatialPoint) :=
  ∫ y, v y*partialD i K.toFun (x-y)

theorem avg_as_convolution (v : SpatialPoint → ℝ) :
    K.avg v = v ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] K.toFun := rfl

theorem smooth_avg {v : SpatialPoint → ℝ} (hv : Continuous v) : ContDiff ℝ (⊤:ℕ∞) (K.avg v) :=
  K.compact.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hv.locallyIntegrable K.smooth

theorem partial_on_kernel {v : SpatialPoint → ℝ} (hv : Continuous v) (i : SpatialIndex) (x : SpatialPoint) :
    partialD i (K.avg v) x=K.derivativeAvg i v x := by
  have h := K.compact.hasFDerivAt_convolution_right (μ:=volume) (L:=ContinuousLinearMap.lsmul ℝ ℝ)
    hv.locallyIntegrable (K.smooth.of_le (by simp) : ContDiff ℝ 1 K.toFun) x
  have he := convolution_precompR_apply (μ:=volume) (𝕜:=ℝ) (L:=ContinuousLinearMap.lsmul ℝ ℝ)
    hv.locallyIntegrable (K.compact.fderiv ℝ) (K.smooth.continuous_fderiv (by simp)) x (spatialDirection i)
  change (fderiv ℝ (v ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] K.toFun) x) (spatialDirection i)=_
  rw [h.fderiv,he]
  rfl

theorem partial_on_value {v : SpatialPoint → ℝ} (hv : ContDiff ℝ 1 v) (i : SpatialIndex) :
    partialD i (K.avg v)=K.avg (partialD i v) :=
  partialD_convolution_eq_of_hasWeakPartial hv.continuous.locallyIntegrable (hasWeakPartial_partialD hv i) K.smooth K.compact

theorem derivativeAvg_of_c1 {v : SpatialPoint → ℝ} (hv : ContDiff ℝ 1 v) (i : SpatialIndex) (x : SpatialPoint) :
    K.derivativeAvg i v x=K.avg (partialD i v) x :=
  (K.partial_on_kernel hv.continuous i x).symm.trans (congrFun (K.partial_on_value hv i) x)

theorem derivativeAvg_int (i : SpatialIndex) (x : SpatialPoint) {v : SpatialPoint → ℝ}
    (hv : ContinuousOn v (closedBall x r)) :
    Integrable (fun y => v y*partialD i K.toFun (x-y)) volume :=
  kernel_product_integrable x ((K.partial_continuous i).comp (continuous_const.sub continuous_id))
    (K.reflected_partial_support x i) hv

theorem derivativeAvg_sum {ι : Type*} (I : Finset ι) (i : SpatialIndex) (f : ι → SpatialPoint → ℝ)
    (x : SpatialPoint) (h : ∀ j∈I, Continuous (f j)) :
    K.derivativeAvg i (fun y => ∑ j∈I, f j y) x = ∑ j∈I, K.derivativeAvg i (f j) x := by
  simp_rw [derivativeAvg,Finset.sum_mul]
  exact integral_finsetSum _ fun j hj => K.derivativeAvg_int i x (h j hj).continuousOn

theorem derivativeAvg_add (i : SpatialIndex) (v w : SpatialPoint → ℝ) (x : SpatialPoint)
    (hv : Continuous v) (hw : Continuous w) :
    K.derivativeAvg i (fun y => v y+w y) x=K.derivativeAvg i v x+K.derivativeAvg i w x := by
  simp_rw [derivativeAvg,add_mul]
  exact integral_add (K.derivativeAvg_int i x hv.continuousOn) (K.derivativeAvg_int i x hw.continuousOn)

theorem centered_product_identity (i : SpatialIndex) (a v : SpatialPoint → ℝ) (x : SpatialPoint)
    (ha : ContDiff ℝ 1 a) (hv : Continuous v) :
    a x*K.derivativeAvg i v x - K.derivativeAvg i (fun y => a y*v y) x +
      v x*K.avg (partialD i a) x =
    K.derivativeAvg i (fun y => (a x-a y)*(v y-v x)) x := by
  let q := fun y => partialD i K.toFun (x-y)
  have vz : Integrable (fun y => v y*q y) := K.derivativeAvg_int i x hv.continuousOn
  have av : Integrable (fun y => a y*v y*q y) := K.derivativeAvg_int i x (ha.continuous.mul hv).continuousOn
  have aa : Integrable (fun y => a y*q y) := K.derivativeAvg_int i x ha.continuous.continuousOn
  have zz := K.derivativeAvg_int i x (continuousOn_const (c:=(1:ℝ)))
  have z0 : (∫ y, q y)=0 := by
    have h := K.derivativeAvg_of_c1 (v:=fun _ => (1:ℝ)) contDiff_const i x
    simpa [derivativeAvg,avg,partialD,q] using h
  have iq : Integrable q volume := by simpa only [one_mul,q] using zz
  rw [← K.derivativeAvg_of_c1 ha i x]
  change a x*(∫ y, v y*q y) - (∫ y, a y*v y*q y) + v x*(∫ y, a y*q y) =
    ∫ y, (a x-a y)*(v y-v x)*q y
  have hid (y) : (a x-a y)*(v y-v x)*q y =
    (a x*(v y*q y) - a y*v y*q y + v x*(a y*q y))-(a x*v x)*q y := by ring
  simp_rw [hid]
  have hleft : Integrable (fun y => a x*(v y*q y)-a y*v y*q y) := (vz.const_mul (a x)).sub av
  have hboth : Integrable (fun y => a x*(v y*q y)-a y*v y*q y+v x*(a y*q y)) := hleft.add (aa.const_mul (v x))
  rw [integral_sub hboth (iq.const_mul (a x*v x)),
    integral_add hleft (aa.const_mul (v x)),integral_sub (vz.const_mul (a x)) av,
    integral_const_mul,integral_const_mul,integral_const_mul,z0,mul_zero,sub_zero]

theorem hessian_of_avg {z : SpatialPoint → ℝ} (hz : ContDiff ℝ 1 z)
    (i j : SpatialIndex) (x : SpatialPoint) :
    partialD j (partialD i (K.avg z)) x = K.derivativeAvg j (partialD i z) x := by
  rw [K.partial_on_value hz i]
  exact K.partial_on_kernel (v:=partialD i z) ((hz.continuous_fderiv one_ne_zero).clm_apply continuous_const) j x

end JSPPenrose.FixedProfileJet.LocalTestKernel
#print axioms JSPPenrose.FixedProfileJet.LocalTestKernel.centered_product_identity

