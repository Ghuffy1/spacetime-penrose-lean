module

public import JSPPenrose.BoundedValueHigherIntegrability
public import LocalCordes
import all LocalCordes
public import Freezing.FromValues
public import WeakPenrose.LocalBochnerSmoothing
import all ProofAffine.GradientAffine
import all Freezing.FromValues

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem local_cordes_higher_moment (matrixBound defect : ℝ) (hM : 0 ≤ matrixBound)
    (hd : 0 ≤ defect) (hd' : defect < 1)
    (center : SpatialPoint) {r R amplitude sourceBound : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hamp : 0 ≤ amplitude) (hsrc : 0 ≤ sourceBound) :
    ∃ β > (0:ℝ), ∃ N ≥ (0:ℝ), ∀ (A : TensorField) (f : SpatialPoint → ℝ)
      (U : Set SpatialPoint), IsOpen U → closedBall center R ⊆ U → ContDiffOn ℝ 2 f U →
      (∀ i j, AEStronglyMeasurable (fun x => A x i j) volume) →
      (∀ i j, ContinuousOn (fun x => A x i j) (closedBall center R)) →
      (∀ x ∈ closedBall center R, |f x| ≤ amplitude) →
      (∀ x ∈ closedBall center R, |principalValue A f x| ≤ sourceBound) →
      (∀ x ∈ closedBall center R, (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (A x i j - (1 : CovariantTensor) i j)^2) ≤ defect^2) →
      (∀ x ∈ closedBall center R, ∀ i j, |A x i j| ≤ matrixBound) →
      (∫ x in closedBall center r, ‖frobeniusHessian f x‖^(2+β)) ≤ N := by
  let I := closedBall center r
  let O := closedBall center R
  let L := sourceBound + 9*matrixBound
  let B := amplitude + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let r' := (r+R)/2
  have hr' : r < r' := by dsimp only [r']; linarith
  have hr'R : r' < R := by dsimp only [r']; linarith
  obtain ⟨δ,hδ,_,hhigher⟩ := exists_cordes_higher_moment_from_value_bound matrixBound defect hM hd hd'
  obtain ⟨K,hK,hm⟩ := hhigher center r' R B L (hr.trans hr'.le) hr'R hB hL
  let β := (6/5:ℝ)*δ
  let q := 2+β
  have hβ : 0<β := by dsimp [β]; positivity
  have hq : 0≤q := by dsimp [q]; positivity
  let N := (5:ℝ)^q*(volume.real I + K)
  refine ⟨β,hβ,N,by dsimp only [N]; positivity,?_⟩
  intro A f U hU hOU hf hAm hAc hfval hfsource hdef hentries
  have hIU := (closedBall_subset_closedBall hrR.le).trans hOU
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  obtain ⟨g,hg,_,_,hjet⟩ :=
    exists_smooth_local_C2_approximation (isCompact_closedBall center R) hU hOU hf (by norm_num : (0:ℝ)<1)
  have hgval (x) (hx : x ∈ O) : |g x| ≤ B := by
    have hdiff : |g x - f x| < 1 := (hjet x hx).1
    have ht : |g x| ≤ |g x-f x|+|f x| := by simpa using abs_add_le (g x-f x) (f x)
    dsimp [B]; linarith only [hdiff,ht,hfval x hx]
  have hgsource (x) (hx : x ∈ O) : |principalValue A g x| ≤ L := by
    have hdif := principalDifference A f g x (hentries x hx)
      (hf.contDiffAt (hU.mem_nhds (hOU hx))) (hg.contDiffAt.of_le (by simp)) (hjet x hx).2.2.le
    have ht : |principalValue A g x| ≤ |principalValue A g x-principalValue A f x|+|principalValue A f x| := by
      simpa using abs_add_le (principalValue A g x-principalValue A f x) (principalValue A f x)
    simp only [mul_one] at hdif
    dsimp [L]; linarith only [ht,hdif,hfsource x hx]
  have hc := FixedAxisFreezing.principal_continuous hg hAc
  have hEpt (x) (hx : x ∈ I) : hessianSquare f x ≤ 2*hessianSquare g x+18 := by
    have hdif := (hjet x (hIO hx)).2.2.le
    have hrev : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x‖ ≤ 1 := by
      exact (norm_sub_rev (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)).le.trans hdif
    simpa using GradientAffine.hessianSquare_of_second_jet_close g f x
      (hg.contDiffAt.of_le (by simp)) (hf.contDiffAt (hU.mem_nhds (hIU hx))) hrev
  have hmoment := (hm A g (principalValue A g) hg hAm hc hgval hgsource hdef hentries (fun _ _ => rfl)).2
  have hsubset : I ⊆ ball center r' := closedBall_subset_ball hr'
  have hclosed := (lintegral_mono_set (f:=fun x => ENNReal.ofReal (‖frobeniusHessian g x‖^q)) hsubset).trans hmoment
  have hcontg : Continuous (fun x => ‖frobeniusHessian g x‖^q) :=
    (continuousOn_univ.mp (continuousOn_frobeniusHessian g univ
      (fun _ _ => hg.contDiffAt))).norm.rpow_const (fun _ => Or.inr hq)
  have hgint : (∫ x in I, ‖frobeniusHessian g x‖^q) ≤ K := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
      hcontg.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hclosed).trans_eq (ENNReal.toReal_ofReal hK)
  have hfcont : ContinuousOn (fun x => ‖frobeniusHessian f x‖^q) I := by
    apply ContinuousOn.rpow_const _ (fun _ _ => Or.inr hq)
    have h := ((GradientAffine.hessianSquare_continuousOn hU hf).mono hIU).sqrt
    apply h.congr
    intro x _
    change ‖frobeniusHessian f x‖ = Real.sqrt (hessianSquare f x)
    rw [←norm_frobeniusHessian_sq, Real.sqrt_sq (norm_nonneg _)]
  let _ : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr (isCompact_closedBall center r).measure_ne_top
  have hgi : IntegrableOn (fun x => ‖frobeniusHessian g x‖^q) I :=
    hcontg.continuousOn.integrableOn_compact (isCompact_closedBall center r)
  have hcomp (x) (hx : x∈I) : ‖frobeniusHessian f x‖^q ≤ (5:ℝ)^q*(1+‖frobeniusHessian g x‖^q) := by
    have hsq := hEpt x hx
    rw [←norm_frobeniusHessian_sq, ←norm_frobeniusHessian_sq] at hsq
    by_cases hz : ‖frobeniusHessian g x‖ ≤ 1
    · have hF : ‖frobeniusHessian f x‖ ≤ 5 := by
        nlinarith only [hsq, pow_le_pow_left₀ (norm_nonneg _) hz 2, norm_nonneg (frobeniusHessian f x)]
      exact (Real.rpow_le_rpow (norm_nonneg _) hF hq).trans (le_mul_of_one_le_right
        (Real.rpow_nonneg (by norm_num) _) (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)))
    · have hG : 1 ≤ ‖frobeniusHessian g x‖ := le_of_not_ge hz
      have hF : ‖frobeniusHessian f x‖ ≤ 5*‖frobeniusHessian g x‖ := by
        nlinarith only [hsq, pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hG 2,
          norm_nonneg (frobeniusHessian f x),norm_nonneg (frobeniusHessian g x)]
      have h := Real.rpow_le_rpow (norm_nonneg _) hF hq
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg (by norm_num) _))
  have hmono := setIntegral_mono_on (hfcont.integrableOn_compact (isCompact_closedBall center r))
    (((integrable_const (1:ℝ)).add hgi).const_mul ((5:ℝ)^q)) isClosed_closedBall.measurableSet hcomp
  change _ ≤ ∫ x in I, (5:ℝ)^q*(1+‖frobeniusHessian g x‖^q) at hmono
  rw [integral_const_mul, integral_add (integrable_const _) hgi, integral_const, measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hgint) (Real.rpow_nonneg (by norm_num) _))

end JSPPenrose.CompactFlatHessian
