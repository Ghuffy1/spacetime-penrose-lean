module

public import Freezing.FromValues
public import WeakPenrose.LocalBochnerSmoothing
import all ProofAffine.GradientAffine
import all Freezing.FromValues

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
open EllipticPdes.Sobolev EllipticPdes.Regularity

private theorem principalDifference (A : TensorField) (f g : SpatialPoint → ℝ)
    (x : SpatialPoint) {M e : ℝ} (hA : ∀ i j, |A x i j| ≤ M)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hclose : ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x‖ ≤ e) :
    |principalValue A g x - principalValue A f x| ≤ 9 * M * e := by
  let D := fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x
  have hn (i : SpatialIndex) : ‖spatialDirection i‖ = 1 := by simp [spatialDirection]
  have he (i j : SpatialIndex) :
      |partialD i (partialD j g) x - partialD i (partialD j f) x| ≤ e := by
    change |partialDerivative i (partialDerivative j g) x - partialDerivative i (partialDerivative j f) x| ≤ e
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hg, Elliptic.secondPartial_eq_fderiv_fderiv hf]
    change ‖D (spatialDirection i) (spatialDirection j)‖ ≤ e
    calc _ ≤ ‖D (spatialDirection i)‖ * ‖spatialDirection j‖ := (D (spatialDirection i)).le_opNorm _
         _ ≤ ‖D‖ := by rw [hn, mul_one]; simpa only [hn, mul_one] using D.le_opNorm (spatialDirection i)
         _ ≤ _ := hclose
  let term := fun i j => A x i j * (partialD i (partialD j g) x - partialD i (partialD j f) x)
  have he' (i j) : |term i j| ≤ M*e := by
    simp only [term,abs_mul]
    exact mul_le_mul (hA i j) (he i j) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))
  have heq : principalValue A g x - principalValue A f x = -(∑ i, ∑ j, term i j) := by
    simp only [principalValue,term,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [heq,abs_neg]
  calc _ ≤ ∑ i, |∑ j, term i j| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ i : SpatialIndex, ∑ j : SpatialIndex, |term i j| :=
         Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _ : SpatialIndex, ∑ _ : SpatialIndex, M*e :=
         Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => he' _ _
       _ = _ := by simp; ring

/-- Uniform local energy bounds for classical C² solutions of a Cordes equation.
The matrix stays fixed during smoothing; no derivative or continuity modulus
of the matrix enters the constants. -/
theorem local_cordes_energies (matrixBound defect : ℝ) (hM : 0 ≤ matrixBound)
    (hd : 0 ≤ defect) (hd' : defect < 1)
    (center : SpatialPoint) {r R amplitude sourceBound : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hamp : 0 ≤ amplitude) (hsrc : 0 ≤ sourceBound) :
    ∃ H ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ (A : TensorField) (f : SpatialPoint → ℝ)
      (U : Set SpatialPoint), IsOpen U → closedBall center R ⊆ U → ContDiffOn ℝ 2 f U →
      (∀ i j, AEStronglyMeasurable (fun x => A x i j) volume) →
      (∀ i j, ContinuousOn (fun x => A x i j) (closedBall center R)) →
      (∀ x ∈ closedBall center R, |f x| ≤ amplitude) →
      (∀ x ∈ closedBall center R, |principalValue A f x| ≤ sourceBound) →
      (∀ x ∈ closedBall center R, (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (A x i j - (1 : CovariantTensor) i j)^2) ≤ defect^2) →
      (∀ x ∈ closedBall center R, ∀ i j, |A x i j| ≤ matrixBound) →
      (∫ x in closedBall center r, hessianSquare f x) ≤ H ∧
      (∫ x in closedBall center r, ‖gradient f x‖^2) ≤ D := by
  let I := closedBall center r
  let O := closedBall center R
  let L := sourceBound + 9*matrixBound
  let B := amplitude + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C,hC,hHess⟩ := exists_cordes_hessian_energy_from_value_bound matrixBound defect hM hd hd'
  obtain ⟨G,hG,hGrad⟩ := exists_cordes_gradient_energy_from_value_bound matrixBound defect hM hd hd'
    center r R B L hr hrR hB hL
  let H := C * volume.real O * (L^2+B^2/(R-r)^4)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨2*H+volume.real I*18,by positivity,2*G+volume.real I*2,by positivity,?_⟩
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
  have hEg : (∫ x in I, hessianSquare g x) ≤ H :=
    hHess A g (principalValue A g) center r R B L hr hrR hB hL hg hAm hc hgval hgsource
      hdef hentries (fun _ _ => rfl)
  have hDg : (∫ x in I, ‖gradient g x‖^2) ≤ G :=
    hGrad A g (principalValue A g) hg hAm hc hgval hgsource hdef hentries (fun _ _ => rfl)
  have hEpt (x) (hx : x ∈ I) : hessianSquare f x ≤ 2*hessianSquare g x+18 := by
    have hdif := (hjet x (hIO hx)).2.2.le
    have hrev : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x‖ ≤ 1 := by
      exact (norm_sub_rev (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)).le.trans hdif
    simpa using GradientAffine.hessianSquare_of_second_jet_close g f x
      (hg.contDiffAt.of_le (by simp)) (hf.contDiffAt (hU.mem_nhds (hIU hx))) hrev
  have hDpt (x) (hx : x ∈ I) : ‖gradient f x‖^2 ≤ 2*‖gradient g x‖^2+2 := by
    have hz := (abs_norm_sub_norm_le (fderiv ℝ g x) (fderiv ℝ f x)).trans (hjet x (hIO hx)).2.1.le
    simp only [gradient,LinearIsometryEquiv.norm_map]
    have h := (abs_le.mp hz).1
    nlinarith only [sq_nonneg (‖fderiv ℝ g x‖-1),
      pow_le_pow_left₀ (norm_nonneg _) (by linarith only [h] : ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ g x‖+1) 2]
  let _ : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall center r).measure_ne_top
  have local_bound (u v : SpatialPoint → ℝ) (bound additive : ℝ)
      (hu : IntegrableOn u I) (hv : IntegrableOn v I)
      (hpoint : ∀ x ∈ I, u x ≤ 2*v x+additive)
      (hint : (∫ x in I, v x) ≤ bound) :
      (∫ x in I, u x) ≤ 2*bound + volume.real I*additive := by
    have hmono := setIntegral_mono_on hu ((hv.const_mul 2).add (integrable_const additive))
      isClosed_closedBall.measurableSet hpoint
    change _ ≤ ∫ x in I, 2*v x+additive at hmono
    rw [integral_add (hv.const_mul 2) (integrable_const additive), integral_const_mul,
      integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hmono
    linarith only [hmono,hint]
  have hGf : ContinuousOn (fun x => ‖gradient f x‖^2) I := by
    change ContinuousOn (fun x => ‖(InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ f x)‖^2) I
    simp only [LinearIsometryEquiv.norm_map]
    exact (((hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hIU).norm.pow 2)
  have hGg : Continuous (fun x => ‖gradient g x‖^2) := by
    simp only [gradient,LinearIsometryEquiv.norm_map]
    exact (hg.continuous_fderiv (by simp)).norm.pow 2
  have hEf := (GradientAffine.hessianSquare_continuousOn hU hf).mono hIU
  have hEgcont := (GradientAffine.hessianSquare_continuousOn isOpen_univ
    (hg.contDiffOn.of_le (by simp))).mono (subset_univ I)
  exact ⟨local_bound _ _ H 18 (hEf.integrableOn_compact (isCompact_closedBall _ _))
    (hEgcont.integrableOn_compact (isCompact_closedBall _ _)) hEpt hEg,
    local_bound _ _ G 2 (hGf.integrableOn_compact (isCompact_closedBall _ _))
      (hGg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) hDpt hDg⟩

/-- Scale-explicit interior Hessian estimate at C² regularity. The constant
is chosen before both radii, all balls and all solution and forcing data. -/
theorem exists_local_cordes_hessian_from_values (matrixBound defect : ℝ)
    (hM : 0 ≤ matrixBound) (hd : 0 ≤ defect) (hd' : defect < 1) :
    ∃ C > (0:ℝ), ∀ (A : TensorField) (f : SpatialPoint → ℝ) (U : Set SpatialPoint)
      (center : SpatialPoint) (r R amplitude sourceBound : ℝ),
      0 ≤ r → r < R → 0 ≤ amplitude → 0 ≤ sourceBound →
      IsOpen U → closedBall center R ⊆ U → ContDiffOn ℝ 2 f U →
      (∀ i j, AEStronglyMeasurable (fun x => A x i j) volume) →
      (∀ i j, ContinuousOn (fun x => A x i j) (closedBall center R)) →
      (∀ x ∈ closedBall center R, |f x| ≤ amplitude) →
      (∀ x ∈ closedBall center R, |principalValue A f x| ≤ sourceBound) →
      (∀ x ∈ closedBall center R, (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (A x i j - (1 : CovariantTensor) i j)^2) ≤ defect^2) →
      (∀ x ∈ closedBall center R, ∀ i j, |A x i j| ≤ matrixBound) →
      (∫ x in closedBall center r, hessianSquare f x) ≤
        C * volume.real (closedBall center R) *
          (sourceBound^2+amplitude^2/(R-r)^4) := by
  obtain ⟨C,hC,henergy⟩ := exists_cordes_hessian_energy_from_value_bound matrixBound defect hM hd hd'
  refine ⟨2*C, by positivity, ?_⟩
  intro A f U center r R amplitude sourceBound hr hrR ha hS hU hOU hf hAm hAc hval hsource hdef hentries
  let I := closedBall center r
  let O := closedBall center R
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  let rhs := fun e : ℝ => 2*(C * volume.real O *
    ((sourceBound+9*matrixBound*e)^2+(amplitude+e)^2/(R-r)^4)) + volume.real I*(18*e^2)
  suffices (∫ x in I, hessianSquare f x) ≤ rhs 0 by
    dsimp [rhs] at this
    simpa only [mul_zero, add_zero, zero_pow (by norm_num : 2≠0), mul_assoc] using this
  have hlim : Tendsto rhs (𝓝[>] (0:ℝ)) (𝓝 (rhs 0)) :=
    (show Continuous rhs by dsimp [rhs]; fun_prop).continuousAt.continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  obtain ⟨g,hg,_,_,hjet⟩ :=
    exists_smooth_local_C2_approximation (isCompact_closedBall center R) hU hOU hf he
  have hgval (x) (hx : x ∈ O) : |g x| ≤ amplitude+e := by
    have hdif : |g x-f x| < e := (hjet x hx).1
    have ht : |g x| ≤ |g x-f x|+|f x| := by simpa using abs_add_le (g x-f x) (f x)
    linarith only [ht,hdif,hval x hx]
  have hgsource (x) (hx : x ∈ O) : |principalValue A g x| ≤ sourceBound+9*matrixBound*e := by
    have hdif := principalDifference A f g x (hentries x hx)
      (hf.contDiffAt (hU.mem_nhds (hOU hx))) (hg.contDiffAt.of_le (by simp)) (hjet x hx).2.2.le
    have ht : |principalValue A g x| ≤ |principalValue A g x-principalValue A f x|+|principalValue A f x| := by
      simpa using abs_add_le (principalValue A g x-principalValue A f x) (principalValue A f x)
    linarith only [ht,hdif,hsource x hx]
  have hEg := henergy A g (principalValue A g) center r R (amplitude+e) (sourceBound+9*matrixBound*e)
    hr hrR (by positivity) (by positivity) hg hAm (FixedAxisFreezing.principal_continuous hg hAc)
    hgval hgsource hdef hentries (fun _ _ => rfl)
  have hEf := ((GradientAffine.hessianSquare_continuousOn hU hf).mono (hIO.trans hOU)).integrableOn_compact
    (μ:=volume) (isCompact_closedBall center r)
  have hEgi := ((GradientAffine.hessianSquare_continuousOn isOpen_univ
    (hg.contDiffOn.of_le (by simp))).mono (subset_univ I)).integrableOn_compact
    (μ:=volume) (isCompact_closedBall center r)
  let _ : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall center r).measure_ne_top
  have hpoint (x) (hx : x ∈ I) : hessianSquare f x ≤ 2*hessianSquare g x+18*e^2 :=
    GradientAffine.hessianSquare_of_second_jet_close g f x (hg.contDiffAt.of_le (by simp))
      (hf.contDiffAt (hU.mem_nhds (hOU (hIO hx))))
      ((norm_sub_rev (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)).le.trans (hjet x (hIO hx)).2.2.le)
  have hmono := setIntegral_mono_on hEf ((hEgi.const_mul 2).add (integrable_const (18*e^2)))
    isClosed_closedBall.measurableSet hpoint
  change _ ≤ ∫ x in I, 2*hessianSquare g x + 18*e^2 at hmono
  rw [integral_add (hEgi.const_mul 2) (integrable_const _),integral_const_mul,
    integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hmono
  exact hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hEg (by norm_num : (0:ℝ) ≤ 2)) le_rfl)

end JSPPenrose.CompactFlatHessian

#print axioms JSPPenrose.CompactFlatHessian.local_cordes_energies
#print axioms JSPPenrose.CompactFlatHessian.exists_local_cordes_hessian_from_values
