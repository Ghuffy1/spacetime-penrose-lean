module
public import BoundaryHessian
import all BoundaryHessian
import all JSPPenrose.LocalCordesL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import JSPPenrose.UniformNondivergenceH2
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff Topology
namespace JSPPenrose.FlatDirichlet
open CompactFlatHessian
private def cutoffSq (η : SpatialPoint → ℝ) (x : SpatialPoint) := η x * η x
private def flux (η u : SpatialPoint → ℝ) (i : SpatialIndex) (x : SpatialPoint) :=
  (cutoffSq η x * u x) * partialD i u x

private theorem cutoff_diff (η : SpatialPoint → ℝ) {x : SpatialPoint} (hη : ContDiffAt ℝ 2 η x)
    (i : SpatialIndex) : partialD i (cutoffSq η) x = 2 * η x * partialD i η x := by
  change partialD i (fun y => η y * η y) x = _
  rw [partialD_product_at (hη.differentiableAt (by norm_num)) (hη.differentiableAt (by norm_num))]
  ring

private theorem cutoff_second (η : SpatialPoint → ℝ) {x : SpatialPoint} (hη : ContDiffAt ℝ 2 η x)
    (i j : SpatialIndex) {a : ℝ} (ha : 0 ≤ a) (hv : |η x| ≤ 1)
    (h1 : ∀ k, |partialD k η x| ≤ a) (h2 : |dd i j η x| ≤ a^2) :
    |dd i j (cutoffSq η) x| ≤ 4*a^2 := by
  change |partialD i (partialD j (fun y => η y * η y)) x| ≤ _
  rw [second_partial_product_at hη hη]

  calc _ ≤ |dd i j η x * η x| + |partialD j η x * partialD i η x| +
      |partialD i η x * partialD j η x| + |η x * dd i j η x| :=
        (abs_add_le ..).trans (add_le_add
          ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl)
       _ ≤ a^2*1+a*a+a*a+1*a^2 := by
         simp only [abs_mul]
         gcongr
         all_goals exact h1 _
       _ = _ := by ring

private theorem flux_estimate {η u : SpatialPoint → ℝ} {x : SpatialPoint} (hη : ContDiffAt ℝ 2 η x)
    (hu : ContDiffAt ℝ 2 u x) (i : SpatialIndex) {a B p t : ℝ}
    (ha : 0 ≤ a) (hB : |u x| ≤ B) (hp : 0 ≤ p) (ht : 0 < t)
    (h1 : |partialD i η x| ≤ a) (h2 : |dd i i (cutoffSq η) x| ≤ 4*a^2) :
    p * (η x*partialD i u x)^2 ≤ 2*p*partialD i (flux η u i) x +
      t * (dd i i (fun y => cutoffSq η y * u y) x)^2 + (12*p*a^2 + p^2/t)*B^2 := by
  let w := fun y => cutoffSq η y * u y
  let v := η x*partialD i u x
  let g := dd i i w x
  let f := partialD i (flux η u i) x
  have hχ : ContDiffAt ℝ 2 (cutoffSq η) x := hη.mul hη
  have hwi := hχ.mul hu
  have hui : ContDiffAt ℝ 1 (partialD i u) x := (hu.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have hid : f = v^2 + u x*g - 2 * (u x*partialD i η x) * v - (u x)^2*dd i i (cutoffSq η) x := by
    dsimp only [f,g,v,w,dd]
    change partialD i (fun y => (cutoffSq η y * u y) * partialD i u y) x = _
    rw [partialD_product_at (hwi.differentiableAt (by norm_num)) (hui.differentiableAt (by norm_num)),
      partialD_product_at (hχ.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num)),second_partial_product_at hχ hu, cutoff_diff η hη]
    simp only [cutoffSq]
    ring
  have hU : (u x)^2 ≤ B^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hB)).mpr hB
  have hd : (partialD i η x)^2 ≤ a^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ha).mpr h1
  have he1 := mul_le_mul hU hd (sq_nonneg _) (sq_nonneg _)
  have he2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) (sq_nonneg (u x))
  have he3 := mul_le_mul_of_nonneg_right hU (sq_nonneg a)
  have he : v^2 ≤ 2*f - 2*u x*g + 12*a^2*B^2 := by
    nlinarith only [sq_nonneg (v-2*(u x*partialD i η x)),hid,he1,he2,he3]
  have hy : -(2*p*u x*g) ≤ t*g^2 + (p^2/t)*B^2 := by
    apply (mul_le_mul_iff_right₀ ht).mp
    field_simp [ht.ne']
    nlinarith only [sq_nonneg (t*g+p*u x),mul_le_mul_of_nonneg_left hU (sq_nonneg p)]
  change p*v^2 ≤ 2*p*f + t*g^2 + _
  nlinarith only [mul_le_mul_of_nonneg_left he hp,hy]




private theorem localized_point {A : TensorField} {η u : SpatialPoint → ℝ} {x : SpatialPoint}
    (hη : ContDiffAt ℝ 2 η x) (hu : ContDiffAt ℝ 2 u x) {a M S B t : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (ht : 0 < t)
    (hηv : |η x| ≤ 1) (h1 : ∀ i, |partialD i η x| ≤ a)
    (h2 : ∀ i j, |dd i j η x| ≤ a^2) (hent : ∀ i j, |A x i j| ≤ M)
    (hsrc : |principalValue A u x| ≤ S) (hval : |u x| ≤ B) :
    let w := fun y => cutoffSq η y * u y
    let P := 5184*M^2
    (principalValue A w x)^2 ≤ t*hessianSquare w x +
      2*(P*a^2)*(∑ i : SpatialIndex, partialD i (flux η u i) x) +
      (4*S^2 + (37*P+3*P^2/t)*a^4*B^2) := by
  intro w P
  let p := P*a^2
  have hp : 0 ≤ p := by dsimp [p,P]; positivity
  have hchi : ContDiffAt ℝ 2 (cutoffSq η) x := hη.mul hη
  have hchiv : |cutoffSq η x| ≤ 1 := by simpa [cutoffSq, abs_mul] using mul_le_mul hηv hηv (abs_nonneg _) (by norm_num)
  have hchi1 (i : SpatialIndex) : |partialD i (cutoffSq η) x| ≤ 2*a*|η x| := by
    rw [cutoff_diff η hη, abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_right_comm]
    gcongr
    exact h1 i
  have hchi2 (i j : SpatialIndex) := cutoff_second η hη i j ha hηv h1 (h2 i j)
  have heq : Elliptic.nondivOperator (fun y => Elliptic.matrixCLM (A y)) (fun _ => 0)
      (fun _ => 0) u x = principalValue A u x := by
    rw [Elliptic.nondivOperator, ← principalValue_eq_negative_trace hu]
    simp
  have est := cutoff_principal_sq_bound A (fun _ => 0) (cutoffSq η) u (principalValue A u)
    hu hchi M 1 (2*a*|η x|) (4*a^2) 0 hM (by norm_num) (by positivity) (by positivity)
    (by norm_num) hent hchiv hchi1 hchi2 (by simp) heq
  simp only [one_pow,mul_one,zero_pow two_ne_zero,mul_zero,zero_add, mul_pow,sq_abs] at est
  have hweight : p*(∑ i : SpatialIndex, (η x * partialD i u x)^2) =
      p*(η x)^2*‖gradient u x‖^2 := by
    rw [gradient_norm_sq_eq_sum]
    simp only [mul_pow,← Finset.mul_sum]
    ring
  have hi := Finset.sum_le_sum (s:= Finset.univ) fun i _ =>
    flux_estimate hη hu i ha hval hp ht (h1 i) (hchi2 i i)
  have hh : (∑ i : SpatialIndex, (dd i i w x)^2) ≤ hessianSquare w x := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => sq_nonneg (dd i j w x)) (Finset.mem_univ i)
  change (∑ i : SpatialIndex, p * (η x*partialD i u x)^2) ≤
    ∑ i : SpatialIndex, (2*p*partialD i (flux η u i) x + t*(dd i i w x)^2 +
      (12*p*a^2+p^2/t)*B^2) at hi
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hi
  rw [hweight] at hi
  have hS2 : (principalValue A u x)^2 ≤ S^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hsrc)).mpr hsrc
  have hB2 : (u x)^2 ≤ B^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hval)).mpr hval
  have hB3 := mul_le_mul_of_nonneg_left hB2 (show 0 ≤ P*a^4 by dsimp [P]; positivity)
  have hsum := mul_le_mul_of_nonneg_left hh ht.le
  change (principalValue A w x)^2 ≤ _ at est
  dsimp only [p,P] at *
  linear_combination (norm := ring_nf) est + hi + hsum + 4*hS2 + hB3
  exact le_rfl




/-- Value-only local Hessian estimate on a flat Dirichlet half-ball. The
coefficient is measured only on the physical side, and no derivative bound for
the solution is assumed. The prefactor and all cutoff scales are explicit. -/
theorem halfball_hessian_from_values :
    ∃ K ≥ (1 : ℝ), ∀ (A : TensorField) (u : SpatialPoint → ℝ) (c : SpatialPoint)
      (U : Set SpatialPoint) {r R M d S B : ℝ},
      0 ≤ r → r < R → IsOpen U → closedBall c R ⊆ U → ContDiffOn ℝ 2 u U →
      (∀ x ∈ closedBall c R, x 0 = 0 → u x = 0) →
      (∀ i j, AEStronglyMeasurable (fun x => A x i j) (volume.restrict H)) →
      0 ≤ M → 0 ≤ d → d < 1 →
      (∀ x ∈ H ∩ closedBall c R, |principalValue A u x| ≤ S) →
      (∀ x ∈ H ∩ closedBall c R, |u x| ≤ B) →
      (∀ x ∈ H ∩ closedBall c R, ∀ i j, |A x i j| ≤ M) →
      (∀ x ∈ H ∩ closedBall c R, (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (A x i j-(1 : CovariantTensor) i j)^2) ≤ d^2) →
      let t := (1-d)^2 / 2
      let P := 5184*M^2
      t*(∫ x in H ∩ closedBall c r, hessianSquare u x) ≤
        volume.real (closedBall c R) * (4*S^2 + (37*P+3*P^2/t)*(K/(R-r))^4*B^2) := by
  obtain ⟨K,hK,hcut⟩ := exists_concentric_second_order_cutoff
  refine ⟨K,hK,?_⟩
  intro A u c U r R M d S B hr hrR hU hOU hu hz hmeas hM hd hd' hsrc hval hent hdef t P
  obtain ⟨η,hη,hc,hs,hone,hηv,hη1,hη2⟩ := hcut c hr hrR
  let O := closedBall c R
  let I := H ∩ closedBall c r
  let a := K/(R-r)
  let w := fun x => cutoffSq η x * u x
  let F := flux η u
  let divF := fun x => ∑ i : SpatialIndex, partialD i (F i) x
  let Q := 4*S^2+(37*P+3*P^2/t)*a^4*B^2
  have hgap := sub_pos.mpr hrR
  have hdg := sub_pos.mpr hd'
  have ht : 0 < t := by dsimp [t]; positivity
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hk : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 1).trans hK
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hk2 : K/(R-r)^2 ≤ a^2 := by
    dsimp [a]
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hK hk]) (sq_nonneg _)
  have hχ : ContDiff ℝ 2 (cutoffSq η) := (hη.mul hη).of_le (by simp)
  have hχsub : tsupport (cutoffSq η) ⊆ tsupport η := tsupport_mul_subset_left
  have hwsub : tsupport w ⊆ O := tsupport_mul_subset_left.trans (hχsub.trans hs)
  have hw : ContDiff ℝ 2 w := contDiff_of_contDiffOn_of_tsupport_subset hU
      (hχ.contDiffOn.mul hu) (hwsub.trans hOU)
  have hwc : HasCompactSupport w := (hc.mul_right : HasCompactSupport (cutoffSq η)).mul_right
  have hwz (x : SpatialPoint) (hx : x 0 = 0) : w x = 0 := by
    by_cases h : x ∈ O
    · simp [w,hz x h hx]
    · exact image_eq_zero_of_notMem_tsupport (fun p => h (hwsub p))
  have hFsub (i) : tsupport (F i) ⊆ O := tsupport_mul_subset_left.trans hwsub
  have hFc (i) : HasCompactSupport (F i) := hwc.mul_right
  have hF (i) : ContDiff ℝ 1 (F i) := by
    apply contDiff_of_contDiffOn_of_tsupport_subset hU _ ((hFsub i).trans hOU)
    apply (hw.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).contDiffOn.mul

    intro x hx
    have hux := hu.contDiffAt (hU.mem_nhds hx)
    exact ((hux.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).contDiffWithinAt
  have hzF (i) : (∫ x in H, partialD i (F i) x) = 0 :=
    halfspace_integral_partial_zero i (F i) (hF i) (hFc i) (fun x hx => by change w x * _ = 0; rw [hwz x hx,zero_mul])
  let μ := volume.restrict H
  have hiF (i) : Integrable (partialD i (F i)) μ :=
    ((((hF i).continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_partialD (hFc i) i)).integrableOn
  have hdiv : Integrable divF μ := integrable_finsetSum _ fun i _ => hiF i
  have hzD : (∫ x, divF x ∂μ) = 0 := by
    dsimp only [divF]
    rw [integral_finsetSum _ (fun i _ => hiF i)]
    simp only [μ,hzF,Finset.sum_const_zero]
  have hess : Integrable (hessianSquare w) μ := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    apply Integrable.integrableOn
    apply Continuous.integrable_of_hasCompactSupport ((cont_dd hw i j).pow 2)
    simpa only [pow_two] using ((hasCompactSupport_partialD (hasCompactSupport_partialD hwc j) i).mul_left : HasCompactSupport (dd i j w * dd i j w))
  have hmeasP : AEStronglyMeasurable (principalValue A w) μ := (Finset.univ.aestronglyMeasurable_fun_sum fun i _ =>
    Finset.univ.aestronglyMeasurable_fun_sum fun j _ => (hmeas i j).mul (cont_dd hw i j).aestronglyMeasurable).neg
  have hO : MeasurableSet O := isClosed_closedBall.measurableSet
  have hfin : μ O ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall c R).measure_ne_top (Measure.restrict_le_self O)
  let major := O.indicator (fun _ : SpatialPoint => Q)
  have hi : Integrable major μ := (integrable_indicator_iff hO).mpr (integrableOn_const hfin)
  let rhs := fun x => t*hessianSquare w x+2*(P*a^2)*divF x+major x
  have hR : Integrable rhs μ := ((hess.const_mul t).add (hdiv.const_mul (2*(P*a^2)))).add hi
  have hbound : (fun x => (principalValue A w x)^2) ≤ᵐ[μ] rhs := (ae_restrict_mem measurable_H).mono fun x hx => by
    by_cases ho : x ∈ O
    · change _ ≤ t*hessianSquare w x+2*(P*a^2)*divF x+O.indicator (fun _ : SpatialPoint => Q) x
      rw [indicator_of_mem ho]
      exact localized_point (hη.contDiffAt.of_le (by simp)) (hu.contDiffAt (hU.mem_nhds (hOU ho)))
        ha hM ht (hηv x) (hη1 x) (fun i j => (hη2 x i j).trans hk2)
        (hent x ⟨hx,ho⟩) (hsrc x ⟨hx,ho⟩) (hval x ⟨hx,ho⟩)
    · have hzz (i j : SpatialIndex) : partialD i (partialD j w) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun v => ho (hwsub (tsupport_partialD_subset j w
          (tsupport_partialD_subset i (partialD j w) v)))
      have hzf (i : SpatialIndex) : partialD i (F i) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun v => ho (hFsub i (tsupport_partialD_subset i (F i) v))
      simp [rhs,divF,hzf,major,ho,hessianSquare,principalValue,hzz]
  have hP : Integrable (fun x => (principalValue A w x)^2) μ := hR.mono' (hmeasP.pow 2)
    (hbound.mono fun x hh => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (principalValue A w x))] using hh)
  have hPI := integral_mono_ae hP hR hbound
  have hspl := integral_add (((hess.const_mul t).add (hdiv.const_mul (2*(P*a^2))))) hi
  simp only [Pi.add_apply] at hspl
  change _ ≤ ∫ x, (t*hessianSquare w x+2*(P*a^2)*divF x)+major x ∂μ at hPI
  rw [hspl,integral_add (hess.const_mul t) (hdiv.const_mul (2*(P*a^2))),
    integral_const_mul,integral_const_mul,hzD,mul_zero,add_zero] at hPI
  have htotal : (∫ x, major x ∂μ) ≤ volume.real O*Q := by
    rw [show major = _ from rfl,integral_indicator hO,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (isCompact_closedBall c R).measure_ne_top (Measure.restrict_le_self O)) hQ
  have hcE := halfspace_cordes hw hwc hwz A d hd hd' (fun x hx => hdef x ⟨hx.1,hwsub hx.2⟩) hP
  change (1-d)^2 * (∫ x, hessianSquare w x ∂μ) ≤ ∫ x, (principalValue A w x)^2 ∂μ at hcE
  have hglobal : t*(∫ x, hessianSquare w x ∂μ) ≤ volume.real O * Q := by
    have hgap' : (1-d)^2 = 2*t := by dsimp [t]; ring
    rw [hgap'] at hcE
    linarith only [hcE,hPI,htotal]
  have hI : MeasurableSet I := measurable_H.inter isClosed_closedBall.measurableSet
  have heq : (∫ x in I, hessianSquare u x) = ∫ x in I, hessianSquare w x := by
    apply setIntegral_congr_fun hI
    intro x hx
    apply hessianSquare_congr_germ
    symm
    filter_upwards [hone x hx.2] with y hy
    simp [w,cutoffSq,hy]
  have hinner : (∫ x in I, hessianSquare w x) ≤ ∫ x in H, hessianSquare w x :=
    setIntegral_mono_set hess (Eventually.of_forall fun x =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => hx.1)
  change t*(∫ x in I, hessianSquare u x) ≤ volume.real O*Q
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hinner ht.le).trans hglobal
#print axioms halfball_hessian_from_values




/-- Flat boundary Morrey decay from affine value approximation. The affine
function agrees with the Dirichlet data on the physical face. -/
theorem halfball_hessian_morrey_of_affine_values (M d S L α : ℝ) (hM : 0 ≤ M)
    (hd : 0 ≤ d) (hd' : d < 1) (hα : α ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ (A : TensorField) (f : SpatialPoint → ℝ) (c : SpatialPoint)
      (U : Set SpatialPoint) (r : ℝ) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ),
      0 < r → r ≤ 1 → IsOpen U → closedBall c (2*r) ⊆ U → ContDiffOn ℝ 2 f U →
      (∀ x ∈ closedBall c (2*r), x 0 = 0 → f x = p x + b) →
      (∀ i j, AEStronglyMeasurable (fun x => A x i j) (volume.restrict H)) →
      (∀ x ∈ H ∩ closedBall c (2*r), |principalValue A f x| ≤ S) →
      (∀ x ∈ H ∩ closedBall c (2*r), |f x - (p x + b)| ≤ L*(2*r)^(1+α)) →
      (∀ x ∈ H ∩ closedBall c (2*r), ∀ i j, |A x i j| ≤ M) →
      (∀ x ∈ H ∩ closedBall c (2*r), (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (A x i j-(1 : CovariantTensor) i j)^2) ≤ d^2) →
      (∫ x in H ∩ closedBall c r, hessianSquare f x) ≤ C*r^(1+2*α) := by
  obtain ⟨K,hK,hm⟩ := halfball_hessian_from_values
  let t := (1-d)^2/2
  let P := 5184*M^2
  let W := 37*P+3*P^2/t
  let V := 8*(Real.pi*4/3)
  have ht : 0 < t := by have := sub_pos.mpr hd'; dsimp [t]; positivity
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨V*(4*S^2+W*K^4*L^2*(2:ℝ)^(2+2*α))/t,by positivity,?_⟩
  intro A f c U r p b hr hr1 hU hOU hf hz hmeas hsrc hval hent hdef
  let u := fun x => f x - (p x + b)
  have hu : ContDiffOn ℝ 2 u U := hf.sub (p.contDiff.contDiffOn.add contDiffOn_const)
  have he (x) (hx : x ∈ closedBall c (2*r)) (i j : SpatialIndex) : dd i j u x = dd i j f x :=
    second_partial_sub_affine (hf.contDiffAt (hU.mem_nhds (hOU hx))) p b i j
  have heP (x) (hx : x ∈ H ∩ closedBall c (2*r)) : principalValue A u x = principalValue A f x := by
    change -(∑ i, ∑ j, A x i j * dd i j u x) = -(∑ i, ∑ j, A x i j * dd i j f x)
    simp only [he x hx.2]
  have hmain := hm A u c U hr.le (by linarith : r < 2*r) hU hOU hu
    (fun x hx hx0 => sub_eq_zero.mpr (hz x hx hx0)) hmeas hM hd hd'
    (fun x hx => (heP x hx) ▸ hsrc x hx) hval hent hdef
  have heq : (∫ x in H ∩ closedBall c r, hessianSquare u x) =
        ∫ x in H ∩ closedBall c r, hessianSquare f x := by
    apply setIntegral_congr_fun (measurable_H.inter isClosed_closedBall.measurableSet)
    intro x hx
    change (∑ i, ∑ j, (dd i j u x)^2) = ∑ i, ∑ j, (dd i j f x)^2
    simp only [he x (closedBall_subset_closedBall (by linarith : r ≤ 2*r) hx.2)]
  change t*(∫ x in H ∩ closedBall c r, hessianSquare u x) ≤
      volume.real (closedBall c (2*r))*(4*S^2 + W*(K/(2*r-r))^4*(L*(2*r)^(1+α))^2) at hmain
  have hvol : volume.real (closedBall c (2*r)) = V*r^(3:ℕ) := by
    simp only [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
    dsimp [V]
    ring
  have hscaled : ((2*r)^(1+α))^(2:ℕ) = (2:ℝ)^(2+2*α)*r^(2+2*α) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le, mul_pow,
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_mul_natCast hr.le]
    rw [show (1+α)*(2:ℕ)=(2:ℝ)+2*α by ring]
  have hpow : r^(3:ℕ)*((2*r)^(1+α))^(2:ℕ)/r^(4:ℕ) =
        (2:ℝ)^(2+2*α)*r^(1+2*α) := by
    rw [hscaled,Real.rpow_add hr 2 (2*α),Real.rpow_add hr 1 (2*α),Real.rpow_two,Real.rpow_one]
    field_simp [hr.ne']
  have hsmall : r^(3:ℕ) ≤ r^(1+2*α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (show 1+2*α ≤ (3:ℝ) by linarith)
  rw [heq,hvol,show 2*r-r=r by ring] at hmain
  rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm _ t]
  refine hmain.trans ?_
  calc _ = V*(4*S^2*r^3 + W*K^4*L^2*(r^3*((2*r)^(1+α))^2/r^4)) := by ring
       _ ≤ V*(4*S^2*r^(1+2*α) + W*K^4*L^2*((2:ℝ)^(2+2*α)*r^(1+2*α))) := by
         rw [hpow]
         exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity)) le_rfl) hV
       _ = _ := by ring
#print axioms halfball_hessian_morrey_of_affine_values

