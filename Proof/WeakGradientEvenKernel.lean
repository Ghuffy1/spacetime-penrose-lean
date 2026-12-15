module
public import WeakGradientLipschitz
public import JSPPenrose.NeumannReflection

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric MeasureTheory CompactFlatHessian NeumannReflection
open EllipticPdes.Sobolev
open scoped Topology ContDiff

/-- One-dimensional coordinate reflection can be imposed on a small test
kernel by averaging it with its reflection. Its derivative costs do not grow. -/
theorem exists_reflection_invariant_test_kernel (normal : SpatialIndex) :
    ∃ L≥(0:ℝ), ∀ r> (0:ℝ), ∃ K : LocalTestKernel r L,
      ∀ y, K.toFun (reflection normal y)=K.toFun y := by
  obtain ⟨L,hL,kernels⟩ := exists_scaled_test_kernel
  refine ⟨L,hL,?_⟩
  intro r hr
  obtain ⟨K⟩ := kernels r hr
  let R := reflection normal
  let p := fun y => (1/2:ℝ)*(K.toFun y+K.toFun (R y))
  have hp : ContDiff ℝ (⊤:ℕ∞) p := contDiff_const.mul (K.smooth.add (K.smooth.comp R.toContinuousLinearEquiv.contDiff))
  have hsup : tsupport p⊆closedBall 0 r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    by_contra hn
    have hn' : R y∉closedBall 0 r := by simpa only [mem_closedBall,dist_zero_right,R.norm_map] using hn
    have h1 := image_eq_zero_of_notMem_tsupport (f:=K.toFun) (fun h => hn (K.support h))
    have h2 := image_eq_zero_of_notMem_tsupport (f:=K.toFun) (fun h => hn' (K.support h))
    exact hy (by simp only [p,h1,h2,add_zero,mul_zero])
  have hpos (x) : 0≤p x := mul_nonneg (by norm_num) (add_nonneg (K.nonneg _) (K.nonneg _))
  have hKR : Integrable (fun y => K.toFun (R y)) volume :=
    (K.smooth.continuous.comp R.continuous).integrable_of_hasCompactSupport (K.compact.comp_homeomorph R.toHomeomorph)
  have hpres (g : SpatialPoint → ℝ) : (∫ y, g (R y))=∫ y, g y :=
    R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding g
  have hmass : (∫ y, p y)=1 := by
    dsimp only [p]
    rw [integral_const_mul, integral_add (K.smooth.continuous.integrable_of_hasCompactSupport K.compact) hKR,hpres,K.mass]; norm_num
  have heven (y) : p (reflection normal y)=p y := by
    simp only [p,R,reflection_involutive]; ring
  refine ⟨⟨p,hp,hsup,hpos,hmass,?_⟩,heven⟩
  intro i
  let d := partialD i K.toFun
  have hconv (y) : partialD i p y = (1/2:ℝ)*(d y+reflectionSign normal i*d (R y)) := by
    have hd := K.smooth.differentiable (by simp)
    have hder := ((hd y).hasFDerivAt.add ((hd (R y)).hasFDerivAt.comp y R.toContinuousLinearEquiv.hasFDerivAt)).const_mul (1/2:ℝ)
    have hrew := NeumannReflection.partialDerivative_comp_reflection hd normal i y
    have hre : fderiv ℝ (fun y => K.toFun (R y)) y (spatialDirection i)=reflectionSign normal i*d (R y) := hrew
    change fderiv ℝ p y (spatialDirection i)=_
    rw [show fderiv ℝ p y = _ from hder.fderiv]
    have hchain := congrArg (fun a : SpatialPoint →L[ℝ] ℝ => a (spatialDirection i)) (((hd (R y)).hasFDerivAt.comp y R.toContinuousLinearEquiv.hasFDerivAt).fderiv)
    change 1/2*(d y+fderiv ℝ K.toFun (R y) (R (spatialDirection i)))=_
    exact congrArg (fun q => 1/2*(d y+q)) (hchain.symm.trans hre)
  have hdc : HasCompactSupport d := K.compact.mono' ((subset_tsupport _).trans (tsupport_partialD_subset i K.toFun))
  have hdi : Integrable d volume := (K.partial_continuous i).integrable_of_hasCompactSupport hdc
  have huri : Integrable (fun y => |d (R y)|) volume :=
    ((K.partial_continuous i).comp R.continuous).abs.integrable_of_hasCompactSupport ((hdc.comp_homeomorph R.toHomeomorph).abs)
  have hpdi := hp.continuous_fderiv (by simp)
  have hpd : Integrable (partialD i p) volume :=
    (hpdi.clm_apply continuous_const).integrable_of_hasCompactSupport
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ((tsupport_partialD_subset i p).trans hsup))
  have hj : (∫ y, |partialD i p y|) ≤ ∫ y, (1/2:ℝ)*(|d y|+|d (R y)|) := by
    apply integral_mono hpd.abs ((hdi.abs.add huri).const_mul _)
    intro y
    change |partialD i p y|≤1/2*(|d y|+|d (R y)|)
    rw [hconv,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_reflectionSign,one_mul])
  rw [integral_const_mul,integral_add hdi.abs huri,hpres (fun y => |d y|)] at hj
  apply (mul_le_mul_of_nonneg_left hj hr.le).trans
  simpa only [show (1/2:ℝ)*((∫ y, |d y|)+(∫ y, |d y|)) = (∫ y, |d y|) by ring] using K.derivativeCost i

/-- The average of an odd reflected field with an invariant kernel is odd. -/
theorem LocalTestKernel.avg_reflection_parity {r L : ℝ} (K : LocalTestKernel r L) (normal : SpatialIndex)
    (hK : ∀ y, K.toFun (reflection normal y)=K.toFun y)
    (v : SpatialPoint → ℝ) (σ : ℝ) (hv : ∀ y, v (reflection normal y)=σ*v y) (x : SpatialPoint) :
    K.avg v (reflection normal x)=σ*K.avg v x := by
  let R := reflection normal
  have h := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (fun y => v y*K.toFun (R x-y))
  change (∫ y, v y*K.toFun (R x-y))=σ*∫ y, v y*K.toFun (x-y)
  rw [←h,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by dsimp only; rw [←map_sub,hK,hv]; ring)

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.exists_reflection_invariant_test_kernel
#print axioms JSPPenrose.FixedProfileJet.LocalTestKernel.avg_reflection_parity
