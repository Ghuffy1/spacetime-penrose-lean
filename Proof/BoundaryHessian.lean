module
public import JSPPenrose.CompactCordesL2
import all JSPPenrose.CompactCordesL2
public import JSPPenrose.HalfSpaceScalarEnergy
public import JSPPenrose.ConcentricSecondOrderCutoff
public import JSPPenrose.UniformCutoffHessian
public import WeakPenrose.LocalBochnerSmoothing
public import EllipticPdes.Regularity.Caccioppoli
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff Topology
namespace JSPPenrose.FlatDirichlet
open CompactFlatHessian
abbrev H := {y : SpatialPoint | 0 < y 0}
private theorem halfspace_integral_partial_zero (j : Fin 3) (ψ : SpatialPoint → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hzero : ∀ x : SpatialPoint, x 0 = 0 → ψ x = 0) :
    (∫ x in {x : SpatialPoint | 0 < x 0}, partialD j ψ x) = 0 := by
  let dir : CartesianPoint := Pi.single j 1
  let field (x : SpatialPoint) := ψ x • dir
  have hfield : ContDiff ℝ 1 field := hψ.smul contDiff_const
  have hsupp : HasCompactSupport field := HasCompactSupport.of_support_subset_isCompact hc (by
    intro x hx
    by_contra hn
    exact hx (by simp [field,image_eq_zero_of_notMem_tsupport hn]))
  have hnormal : ∀ x : SpatialPoint, x 0 = 0 → field x 0 = 0 := by
    intro x hx
    simp [field,hzero x hx]
  have hdiv := (integral_spatialDivergence_halfSpace_eq_zero field hsupp hfield.contDiffOn hnormal).2
  have heq (x : SpatialPoint) : spatialDivergence field x = partialD j ψ x := by
    have deriv := ((hψ.differentiable (by norm_num) x).hasFDerivAt.smul_const dir).fderiv
    unfold spatialDivergence
    change (∑ i : Fin 3, fderiv ℝ (fun t => ψ t • dir) x (spatialDirection i) i) = _
    rw [deriv]
    simp [dir, ContinuousLinearMap.smulRight_apply, Pi.single_apply, partialD, spatialDirection]
  simpa only [heq] using hdiv



private theorem trace_tangent {u : SpatialPoint → ℝ} (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x : SpatialPoint, x 0 = 0 → u x = 0)
    {j : SpatialIndex} (hj : j ≠ 0) {x : SpatialPoint} (hx : x 0 = 0) :
    partialD j u x = 0 := by
  let e := spatialDirection j
  let line (s : ℝ) := x + s • e
  have hz : (fun s => u (line s)) = fun _ : ℝ => 0 := by
    funext s
    apply hzero
    simp [line, e, spatialDirection, hx, Ne.symm hj]
  have hl : HasDerivAt line e 0 := by
    change HasDerivAt (fun s : ℝ => x + s • e) e 0
    rw [hasDerivAt_const_add_iff]
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e
  have hd : HasDerivAt (fun s => u (line s)) (partialD j u (line 0)) 0 :=
    (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ hl
  rw [hz] at hd
  simpa [line] using hd.unique (hasDerivAt_const 0 (0 : ℝ))

private theorem half_parts (j : SpatialIndex) {u v : SpatialPoint → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport u)
    (hz : ∀ x : SpatialPoint, x 0 = 0 → u x = 0) :
    (∫ x in H, v x * partialD j u x) = -∫ x in H, partialD j v x * u x := by
  have hdu : Continuous (partialD j u) := (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdv : Continuous (partialD j v) := (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hprod := halfspace_integral_partial_zero j (fun x => v x * u x)
    (hv.mul hu) hc.mul_left (fun x hx => by rw [hz x hx,mul_zero])
  rw [EllipticPdes.Regularity.partialD_mul (hv.differentiable (by norm_num)) (hu.differentiable (by norm_num)) j] at hprod
  have split := integral_add (μ := volume.restrict H)
      (((hv.continuous.mul hdu).integrable_of_hasCompactSupport
        ((hasCompactSupport_partialD hc j).mul_left : HasCompactSupport (v * partialD j u))).integrableOn)
      (((hdv.mul hu.continuous).integrable_of_hasCompactSupport
        (hc.mul_left : HasCompactSupport (partialD j v * u))).integrableOn)
  simp only [Pi.mul_apply] at split
  rw [split] at hprod
  linarith only [hprod]

private theorem mixed_tangent {u v : SpatialPoint → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hc : HasCompactSupport u)
    (hz : ∀ x : SpatialPoint, x 0 = 0 → u x = 0) (i j : SpatialIndex) (hj : j ≠ 0) :
    (∫ x in H, partialD i (partialD j v) x * partialD i (partialD j u) x) =
      ∫ x in H, partialD i (partialD i v) x * partialD j (partialD j u) x := by
  have hfirst := contDiff_partialD hv i
  have hsecond := contDiff_partialD hv j
  have huj : ContDiff ℝ 1 (partialD j u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have htriple : partialD i (partialD i (partialD j v)) =
      partialD j (partialD i (partialD i v)) := by
    rw [partialD_commute hv i j]
    exact partialD_commute hfirst i j
  have hleft := half_parts i huj ((contDiff_partialD hsecond i).of_le (by simp))
    (hasCompactSupport_partialD hc j) (fun _ h => trace_tangent hu hz hj h)
  have hright := half_parts j huj ((contDiff_partialD hfirst i).of_le (by simp))
    (hasCompactSupport_partialD hc j) (fun _ h => trace_tangent hu hz hj h)
  rw [htriple] at hleft
  exact hleft.trans hright.symm



private abbrev dd (i j : SpatialIndex) (u : SpatialPoint → ℝ) := partialD i (partialD j u)

private theorem cont_dd {u : SpatialPoint → ℝ} (hu : ContDiff ℝ 2 u) (i j : SpatialIndex) :
    Continuous (dd i j u) := by
  have hv : ContDiff ℝ 1 (partialD j u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem second_difference {u v : SpatialPoint → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (x : SpatialPoint) (i j : SpatialIndex) {e : ℝ}
    (h : ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ u) x‖ < e) :
    |dd i j v x - dd i j u x| ≤ e := by
  let D := fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ u) x
  have hn (k : SpatialIndex) : ‖spatialDirection k‖ = 1 := by simp [spatialDirection]
  change |partialDerivative i (partialDerivative j v) x - partialDerivative i (partialDerivative j u) x| ≤ e
  rw [Elliptic.secondPartial_eq_fderiv_fderiv hv.contDiffAt, Elliptic.secondPartial_eq_fderiv_fderiv hu.contDiffAt]
  change ‖D (spatialDirection i) (spatialDirection j)‖ ≤ e
  calc _ ≤ ‖D (spatialDirection i)‖ * ‖spatialDirection j‖ := (D (spatialDirection i)).le_opNorm _
       _ ≤ ‖D‖ := by rw [hn, mul_one]; simpa only [hn, mul_one] using D.le_opNorm (spatialDirection i)
       _ ≤ _ := h.le

private theorem integral_mult_close {u v w : SpatialPoint → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) (hc : HasCompactSupport u)
    {eps : ℝ} (_he : 0 ≤ eps) (h : ∀ x ∈ tsupport u, |w x - v x| ≤ eps) :
    |(∫ x in H, w x * u x) - (∫ x in H, v x * u x)| ≤ eps * ∫ x in H, |u x| := by
  have wi : IntegrableOn (fun x => w x * u x) H :=
    ((hw.mul hu).integrable_of_hasCompactSupport hc.mul_left).integrableOn
  have vi : IntegrableOn (fun x => v x * u x) H :=
    ((hv.mul hu).integrable_of_hasCompactSupport hc.mul_left).integrableOn
  have ui : IntegrableOn (fun x => |u x|) H := (hu.integrable_of_hasCompactSupport hc).integrableOn.abs
  rw [← integral_sub wi vi, ← integral_const_mul]
  calc _ ≤ ∫ x in H, |w x*u x-v x*u x| := abs_integral_le_integral_abs
       _ ≤ _ := by
         apply integral_mono (wi.sub vi).abs (ui.const_mul eps)
         intro x
         change |w x*u x - v x*u x| ≤ eps * |u x|
         rw [← sub_mul,abs_mul]
         by_cases hx : x ∈ tsupport u
         · exact mul_le_mul_of_nonneg_right (h x hx) (abs_nonneg _)
         · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem mixed_tangent_C2 {u : SpatialPoint → ℝ}
    (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hz : ∀ x : SpatialPoint, x 0 = 0 → u x = 0) (i j : SpatialIndex) (hj : j ≠ 0) :
    (∫ x in H, dd i j u x ^ 2) = ∫ x in H, dd i i u x * dd j j u x := by
  let a := ∫ x in H, dd i j u x * dd i j u x
  let b := ∫ x in H, dd i i u x * dd j j u x
  let m := (∫ x in H, |dd i j u x|) + ∫ x in H, |dd j j u x|
  have hc' (k l : SpatialIndex) := hasCompactSupport_partialD (hasCompactSupport_partialD hc l) k
  have hs (k l : SpatialIndex) : tsupport (dd k l u) ⊆ tsupport u :=
    (tsupport_partialD_subset k _).trans (tsupport_partialD_subset l _)
  have he (eps : ℝ) (heps : 0 < eps) : |a-b| ≤ eps*m := by
    obtain ⟨v,hv,_,_,hjet⟩ := exists_smooth_local_C2_approximation hc isOpen_univ (subset_univ _)
      hu.contDiffOn heps
    have hv' : ContDiff ℝ 2 v := hv.of_le (by simp)
    have hdiff (k l : SpatialIndex) (x : SpatialPoint) (hx : x ∈ tsupport u) :=
      second_difference hu hv' x k l (hjet x hx).2.2
    have h1 := integral_mult_close (cont_dd hu i j) (cont_dd hu i j) (cont_dd hv' i j) (hc' i j)
      heps.le (fun x hx => hdiff i j x (hs i j hx))
    have h2 := integral_mult_close (cont_dd hu j j) (cont_dd hu i i) (cont_dd hv' i i) (hc' j j)
      heps.le (fun x hx => hdiff i i x (hs j j hx))
    have hmix := mixed_tangent hu hv hc hz i j hj
    change (∫ x in H, dd i j v x * dd i j u x) = ∫ x in H, dd i i v x * dd j j u x at hmix
    rw [hmix] at h1
    let t := ∫ x in H, dd i i v x * dd j j u x
    change |t-a| ≤ _ at h1
    change |t-b| ≤ _ at h2
    rw [abs_sub_comm t a] at h1
    calc |a-b| ≤ |a-t| + |t-b| := abs_sub_le .. 
         _ ≤ eps*m := by dsimp [m]; rw [mul_add]; exact add_le_add h1 h2
  have hab : a = b := by
    by_contra hne
    have hd : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hM : 0 < |m|+1 := by positivity
    have h := he (|a-b|/(|m|+1)) (div_pos hd hM)
    rw [div_mul_eq_mul_div,le_div_iff₀ hM] at h
    exact (not_le.mpr (mul_lt_mul_of_pos_left (by linarith only [le_abs_self m] : m < |m|+1) hd)) h
  simpa only [a,b,pow_two] using hab



private theorem mixed_C2 {u : SpatialPoint → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hz : ∀ x : SpatialPoint, x 0 = 0 → u x = 0) (i j : SpatialIndex) :
    (∫ x in H, dd i j u x ^ 2) = ∫ x in H, dd i i u x * dd j j u x := by
  by_cases hj : j ≠ 0
  · exact mixed_tangent_C2 hu hc hz i j hj
  by_cases hi : i ≠ 0
  · have eqd : dd i j u = dd j i u := funext fun x => partialD_commute_at hu.contDiffAt i j
    rw [eqd, mixed_tangent_C2 hu hc hz j i hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  · have h : i = j := (not_not.mp hi).trans (not_not.mp hj).symm
    simp [h,pow_two]

/-- Flat Dirichlet Miranda–Talenti identity for compact C² profiles. -/
theorem halfspace_hessian_eq_laplacian {u : SpatialPoint → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) (hz : ∀ x : SpatialPoint, x 0 = 0 → u x = 0) :
    (∫ x in H, hessianSquare u x) = ∫ x in H, (euclideanLaplacian u x)^2 := by
  have hs (i j : SpatialIndex) := hasCompactSupport_partialD (hasCompactSupport_partialD hc j) i
  have hsecond (i j : SpatialIndex) : IntegrableOn (fun x => (dd i j u x)^2) H := by
    have h : IntegrableOn (fun x => dd i j u x * dd i j u x) H := (((cont_dd hu i j).mul (cont_dd hu i j)).integrable_of_hasCompactSupport
      (hs i j).mul_left).integrableOn
    simpa only [pow_two] using h
  have hproduct (i j : SpatialIndex) : IntegrableOn (fun x => dd i i u x * dd j j u x) H :=
    (((cont_dd hu i i).mul (cont_dd hu j j)).integrable_of_hasCompactSupport (hs j j).mul_left).integrableOn
  calc
    _ = ∑ i : SpatialIndex, ∑ j : SpatialIndex, ∫ x in H, (dd i j u x)^2 := by
      unfold hessianSquare
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hsecond i j))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hsecond i j)
    _ = ∑ i : SpatialIndex, ∑ j : SpatialIndex, ∫ x in H, dd i i u x * dd j j u x := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mixed_C2 hu hc hz i j
    _ = ∫ x in H, ∑ i : SpatialIndex, ∑ j : SpatialIndex, dd i i u x * dd j j u x := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hproduct i j))]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => hproduct i j)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [euclideanLaplacian, ← partialD_eq_partialDerivative, dd, pow_two,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
#print axioms halfspace_hessian_eq_laplacian



private theorem measurable_H : MeasurableSet H := measurableSet_lt measurable_const
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable

/-- A Cordes estimate in the physical half-space with the sharp defect factor.
The coefficient can be merely measurable. Only its contraction with the Hessian
must be square-integrable. -/
theorem halfspace_cordes {u : SpatialPoint → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) (hz : ∀ x : SpatialPoint, x 0 = 0 → u x = 0)
    (A : TensorField) (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1)
    (hA : ∀ x ∈ H ∩ tsupport u, (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (A x i j-(1 : CovariantTensor) i j)^2) ≤ d^2)
    (hP : IntegrableOn (fun x => (principalValue A u x)^2) H) :
    (1-d)^2 * (∫ x in H, hessianSquare u x) ≤ ∫ x in H, (principalValue A u x)^2 := by
  have hess : IntegrableOn (hessianSquare u) H := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    apply Integrable.integrableOn
    apply Continuous.integrable_of_hasCompactSupport ((cont_dd hu i j).pow 2)
    simpa only [pow_two] using ((hasCompactSupport_partialD (hasCompactSupport_partialD hc j) i).mul_left : HasCompactSupport (dd i j u * dd i j u))
  have hlap : IntegrableOn (fun x => (euclideanLaplacian u x)^2) H := by
    have hh : Continuous (euclideanLaplacian u) := continuous_finsetSum _ fun i _ => cont_dd hu i i
    apply Integrable.integrableOn
    apply Continuous.integrable_of_hasCompactSupport (hh.pow 2)
    have hcLap : HasCompactSupport (euclideanLaplacian u) := by
      exact HasCompactSupport.finset_sum (s := Finset.univ) fun i _ => hasCompactSupport_partialD (hasCompactSupport_partialD hc i) i
    simpa only [pow_two] using (hcLap.mul_left : HasCompactSupport (euclideanLaplacian u * euclideanLaplacian u))
  let err (x : SpatialPoint) := matrixContraction (A x-1) (fun i j => dd i j u x)
  have he (x : SpatialPoint) (hx : x ∈ H) : (err x)^2 ≤ d^2 * hessianSquare u x := by
    by_cases hs : x ∈ tsupport u
    · exact defect_contraction_sq_le A u x d (hA x ⟨hx,hs⟩)
    · have hzero (i j : SpatialIndex) : dd i j u x = 0 := image_eq_zero_of_notMem_tsupport
          fun p => hs (tsupport_partialD_subset j u (tsupport_partialD_subset i (partialD j u) p))
      change (∑ i : SpatialIndex, ∑ j : SpatialIndex, (A x - 1) i j * dd i j u x)^2 ≤ d^2 * ∑ i : SpatialIndex, ∑ j : SpatialIndex, dd i j u x ^2
      simp [hzero]
  have hid (x : SpatialPoint) : euclideanLaplacian u x = -err x - principalValue A u x :=
    laplacian_eq_defect_add_principal A u x
  have hid2 := halfspace_hessian_eq_laplacian hu hc hz
  by_cases hz' : d=0
  · have heq : (fun x => (euclideanLaplacian u x)^2) =ᵐ[volume.restrict H]
        (fun x => (principalValue A u x)^2) := (ae_restrict_mem measurable_H).mono fun x hx => by
          have ee := he x hx
          simp only [hz',zero_pow two_ne_zero,zero_mul] at ee
          have z := sq_eq_zero_iff.mp (le_antisymm ee (sq_nonneg _))
          simp [hid x,z]
    rw [hz',sub_zero,one_pow,one_mul,hid2,integral_congr_ae heq]
  have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hz')
  have hw (x : SpatialPoint) (hx : x ∈ H) : d*(1-d)*(euclideanLaplacian u x)^2 ≤
      (1-d)*d^2*hessianSquare u x + d*(principalValue A u x)^2 := by
    have hh := mul_le_mul_of_nonneg_left (he x hx) (sub_nonneg.mpr hd'.le)
    have hy := sq_nonneg ((1-d)*err x-d*principalValue A u x)
    rw [hid x]
    nlinarith only [hh,hy]
  have hint := integral_mono_ae (hlap.const_mul (d*(1-d)))
      ((hess.const_mul ((1-d)*d^2)).add (hP.const_mul d))
      ((ae_restrict_mem measurable_H).mono fun x hx => hw x hx)
  change (∫ x in H, d*(1-d)*(euclideanLaplacian u x)^2) ≤
    ∫ x in H, (1-d)*d^2*hessianSquare u x + d*(principalValue A u x)^2 at hint
  rw [integral_add (hess.const_mul ((1-d)*d^2)) (hP.const_mul d),
    integral_const_mul,integral_const_mul,integral_const_mul,← hid2] at hint
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [hint]
#print axioms halfspace_cordes




open Metric
/-- A concentric half-ball Hessian estimate, including the cutoff scale. On the
physical face the scalar has zero trace. The regularity assumption is chart-local;
all coefficient and lower-order bounds are imposed on the physical side alone. -/
theorem halfball_hessian_energy :
    ∃ K ≥ (1 : ℝ), ∀ (A : TensorField) (u : SpatialPoint → ℝ) (c : SpatialPoint)
      (U : Set SpatialPoint) {r R M d S G B : ℝ},
      0 ≤ r → r < R → IsOpen U → closedBall c R ⊆ U → ContDiffOn ℝ 2 u U →
      (∀ x ∈ closedBall c R, x 0 = 0 → u x = 0) →
      (∀ i j, AEStronglyMeasurable (fun x => A x i j) (volume.restrict H)) →
      0 ≤ M → 0 ≤ d → d < 1 → 0 ≤ S → 0 ≤ G → 0 ≤ B →
      (∀ x ∈ H ∩ closedBall c R, |principalValue A u x| ≤ S) →
      (∀ x ∈ H ∩ closedBall c R, ‖gradient u x‖ ≤ G) →
      (∀ x ∈ H ∩ closedBall c R, |u x| ≤ B) →
      (∀ x ∈ H ∩ closedBall c R, ∀ i j, |A x i j| ≤ M) →
      (∀ x ∈ H ∩ closedBall c R, (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (A x i j-(1 : CovariantTensor) i j)^2) ≤ d^2) →
      (1-d)^2*(∫ x in H ∩ closedBall c r, hessianSquare u x) ≤
      volume.real (closedBall c R) * (4*S^2 +
        1296*M^2*(K/(R-r))^2*G^2 + 324*M^2*(K/(R-r)^2)^2*B^2) := by
  obtain ⟨K,hK,hcut⟩ := exists_concentric_second_order_cutoff
  refine ⟨K,hK,?_⟩
  intro A u c U r R M d S G B hr hrR hU hOU hu hz hmeas hM hd hd' hS hG hB hsrc hgrad hval hent hdef
  obtain ⟨η,hη,hc,hs,hone,hηv,hη1,hη2⟩ := hcut c hr hrR
  let O := closedBall c R
  let I := H ∩ closedBall c r
  let w := fun x => η x * u x
  let Q := 4*S^2 + 1296*M^2*(K/(R-r))^2*G^2 + 324*M^2*(K/(R-r)^2)^2*B^2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hk : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 1).trans hK
  have hgap := sub_pos.mpr hrR
  have hwsub : tsupport w ⊆ O := tsupport_mul_subset_left.trans hs
  have hw : ContDiff ℝ 2 w := contDiff_of_contDiffOn_of_tsupport_subset hU
    (((hη.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffOn).mul hu) (hwsub.trans hOU)
  have hwc : HasCompactSupport w := hc.mul_right
  have hwz (x : SpatialPoint) (hx : x 0 = 0) : w x = 0 := by
    by_cases h : x ∈ O
    · simp [w,hz x h hx]
    · exact image_eq_zero_of_notMem_tsupport (fun p => h (hwsub p))
  have hzero (x : SpatialPoint) (hx : x ∉ O) : (principalValue A w x)^2 = 0 := by
    have hdd (i j : SpatialIndex) : partialD i (partialD j w) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun p => hx (hwsub (tsupport_partialD_subset j w
        (tsupport_partialD_subset i (partialD j w) p)))
    simp [principalValue,hdd]
  have hp (x : SpatialPoint) (hx : x ∈ H ∩ O) : (principalValue A w x)^2 ≤ Q := by
    have hf := hu.contDiffAt (hU.mem_nhds (hOU hx.2))
    have heq : Elliptic.nondivOperator (fun y => Elliptic.matrixCLM (A y)) (fun _ => 0)
        (fun _ => 0) u x = principalValue A u x := by
      rw [Elliptic.nondivOperator, ← principalValue_eq_negative_trace hf]
      simp
    have est := cutoff_principal_sq_bound A (fun _ => 0) η u (principalValue A u)
      hf (hη.contDiffAt.of_le (by simp)) M 1 (K/(R-r)) (K/(R-r)^2) 0 hM
      (by norm_num) (by positivity) (by positivity) (by norm_num) (hent x hx)
      (hηv x) (hη1 x) (hη2 x) (by simp) heq
    simp only [one_pow,mul_one,zero_pow two_ne_zero,mul_zero,zero_add] at est
    have hS2 : (principalValue A u x)^2 ≤ S^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hS).mpr (hsrc x hx)
    have hG2 : ‖gradient u x‖^2 ≤ G^2 := (sq_le_sq₀ (norm_nonneg _) hG).mpr (hgrad x hx)
    have hB2 : (u x)^2 ≤ B^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hval x hx)
    exact est.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hS2 (by norm_num))
      (mul_le_mul_of_nonneg_left hG2 (by positivity))) (mul_le_mul_of_nonneg_left hB2 (by positivity)))
  let μ := volume.restrict H
  have hmeasP : AEStronglyMeasurable (principalValue A w) μ := (Finset.univ.aestronglyMeasurable_fun_sum fun i _ =>
    Finset.univ.aestronglyMeasurable_fun_sum fun j _ => (hmeas i j).mul (cont_dd hw i j).aestronglyMeasurable).neg
  have hO : MeasurableSet O := isClosed_closedBall.measurableSet
  have hfin : μ O ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall c R).measure_ne_top (Measure.restrict_le_self O)
  let major := O.indicator (fun _ : SpatialPoint => Q)
  have hi : Integrable major μ := (integrable_indicator_iff hO).mpr (integrableOn_const hfin)
  have hmaj : (fun x => (principalValue A w x)^2) ≤ᵐ[μ] major := (ae_restrict_mem measurable_H).mono fun x hx => by
    by_cases ho : x ∈ O
    · simpa only [major,indicator_of_mem ho] using hp x ⟨hx,ho⟩
    · simp [major,ho,hzero x ho]
  have hP : Integrable (fun x => (principalValue A w x)^2) μ := hi.mono' (hmeasP.pow 2)
    (hmaj.mono fun x hh => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (principalValue A w x))] using hh)
  have hPI := integral_mono_ae hP hi hmaj
  have htotal : (∫ x, major x ∂μ) ≤ volume.real O*Q := by
    rw [show major = _ from rfl, integral_indicator hO, setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (isCompact_closedBall c R).measure_ne_top (Measure.restrict_le_self O)) hQ
  have hcE := halfspace_cordes hw hwc hwz A d hd hd' (fun x hx => hdef x ⟨hx.1,hwsub hx.2⟩) hP
  have hI : MeasurableSet I := measurable_H.inter isClosed_closedBall.measurableSet
  have heq : (∫ x in I, hessianSquare u x) = ∫ x in I, hessianSquare w x := by
    apply setIntegral_congr_fun hI
    intro x hx
    apply hessianSquare_congr_germ
    symm
    filter_upwards [hone x hx.2] with y hy
    simp [w,hy]
  have hess : IntegrableOn (hessianSquare w) H := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    apply Integrable.integrableOn
    apply Continuous.integrable_of_hasCompactSupport ((cont_dd hw i j).pow 2)
    simpa only [pow_two] using ((hasCompactSupport_partialD (hasCompactSupport_partialD hwc j) i).mul_left : HasCompactSupport (dd i j w * dd i j w))
  have hinner : (∫ x in I, hessianSquare w x) ≤ ∫ x in H, hessianSquare w x :=
    setIntegral_mono_set hess (Eventually.of_forall fun x =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => hx.1)
  change (1-d)^2*(∫ x in I, hessianSquare u x) ≤ volume.real O * Q
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hinner (sq_nonneg _)).trans (hcE.trans (hPI.trans htotal))
#print axioms halfball_hessian_energy


