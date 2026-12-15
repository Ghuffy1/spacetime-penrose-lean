module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import JSPPenrose.MeanPoincareBall
public import JSPPenrose.CompactFlatHessianEstimate
public import JSPPenrose.CompactSupportRellich
public import JSPPenrose.ScalarInteriorH2
public import WeakPenrose.LocalBochnerSmoothing
public import JSPPenrose.CoordinateCovariantHessian
public import ProfileEstimates.GradientPhase

@[expose] public section

noncomputable section
namespace JSPPenrose.GradientAffine

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

private theorem continuous_integrableOn_ball {V : Type*} [NormedAddCommGroup V]
    (c : SpatialPoint) (r : ℝ) {f : SpatialPoint → V} (hf : ContinuousOn f (closedBall c r)) :
    IntegrableOn f (ball c r) :=
  (hf.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall

private theorem integral_norm_sq {V : Type*} [NormedAddCommGroup V] {f : SpatialPoint → V}
    {μ : Measure SpatialPoint} (h : MemLp f 2 μ) :
    (∫ y, ‖f y‖^2 ∂μ) = (eLpNorm f 2 μ).toReal^2 := by
  have hf : lpNorm f 2 μ = (∫ y, ‖f y‖^2 ∂μ)^(1/2:ℝ) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, one_div] using
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠⊤) h.aestronglyMeasurable
  have he : lpNorm f 2 μ = (eLpNorm f 2 μ).toReal := by simp [lpNorm]
  rw [←he,hf,←Real.rpow_mul_natCast (integral_nonneg fun _ => sq_nonneg _) (1/2:ℝ) 2]
  norm_num

private theorem continuous_memLp_on_ball {V : Type*} [NormedAddCommGroup V]
    (c : SpatialPoint) (r : ℝ) {f : SpatialPoint → V} (hf : ContinuousOn f (closedBall c r)) :
    MemLp f 2 (volume.restrict (ball c r)) := by
  let _ : IsFiniteMeasure (volume.restrict (ball c r)) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨T,hT⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) T
    ((ae_restrict_mem measurableSet_ball).mono (fun _ hy => hT _ (ball_subset_closedBall hy)))

private theorem squared_mean_poincare :
    ∃ P > (0:ℝ), ∀ (c : SpatialPoint) (r : ℝ), 0 < r → ∀ f : SpatialPoint → ℝ, ContDiff ℝ ∞ f →
      (∫ y in ball c r, (f y-(⨍ z in ball c r, f z))^2) ≤
        (P*r)^2*(∫ y in ball c r, ‖fderiv ℝ f y‖^2) := by
  obtain ⟨P,hP,h⟩ := exists_mean_poincare_ball_constant
  refine ⟨P,hP,?_⟩
  intro c r hr f hf
  let μ := volume.restrict (ball c r)
  let u := fun y => f y-(⨍ z in ball c r, f z)
  have hu : Continuous u := hf.continuous.sub continuous_const
  have hd := continuous_memLp_on_ball c r (hf.continuous_fderiv (by simp)).continuousOn
  have hm := continuous_memLp_on_ball c r hu.continuousOn
  have h₁ := h f hf c hr 2 (by norm_num) (by norm_num)
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd.ne) h₁
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_pos hP hr).le] at h₂
  change (eLpNorm u 2 μ).toReal ≤ P*r*(eLpNorm (fderiv ℝ f) 2 μ).toReal at h₂
  have hu' : (∫ y in ball c r, u y^2) = (eLpNorm u 2 μ).toReal^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using integral_norm_sq hm
  change (∫ y in ball c r, u y^2) ≤ _
  rw [hu',integral_norm_sq hd,←mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h₂ 2

/-- Small Euclidean squared Hessian gives one affine map simultaneously
controlling the mean squared value and gradient error, with constants
chosen before the function. -/
theorem smooth_mean_affine_energy :
    ∃ P > (0:ℝ), ∀ (c : SpatialPoint) (r : ℝ), 0 < r → ∀ f : SpatialPoint → ℝ, ContDiff ℝ ∞ f →
      ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ a : ℝ,
      (∫ y in ball c r, ‖fderiv ℝ f y-p‖^2) ≤ (P*r)^2*(∫ y in ball c r, CompactFlatHessian.hessianSquare f y) ∧
      (∫ y in ball c r, (f y-(p y+a))^2) ≤ (P*r)^4*(∫ y in ball c r, CompactFlatHessian.hessianSquare f y) := by
  obtain ⟨P,hP,h⟩ := squared_mean_poincare
  refine ⟨P,hP,?_⟩
  intro c r hr f hf
  let O := ball c r
  let g := fun i : SpatialIndex => partialD i f
  have hg (i : SpatialIndex) : ContDiff ℝ ∞ (g i) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let m := fun i : SpatialIndex => ⨍ z in O, g i z
  let p : SpatialPoint →L[ℝ] ℝ := ∑ i, m i • (EuclideanSpace.proj i)
  have hp (i : SpatialIndex) : p (spatialDirection i)=m i := by
    simp [p,spatialDirection]
  let v := fun y => f y-p y
  let a := ⨍ y in O, v y
  refine ⟨p,a,?_⟩
  have hv : ContDiff ℝ ∞ v := hf.sub p.contDiff
  have hDv (y : SpatialPoint) : fderiv ℝ v y=fderiv ℝ f y-p := by
    exact (((hf.differentiable (by simp) y).hasFDerivAt).sub p.hasFDerivAt).fderiv
  have hsum (y : SpatialPoint) : ‖fderiv ℝ f y-p‖^2 = ∑ i, (g i y-m i)^2 := by
    rw [CompactSupportRellich.norm_sq_clm_eq_sum_apply_single]
    apply Finset.sum_congr rfl
    intro i _
    change ((fderiv ℝ f y) (spatialDirection i)-p (spatialDirection i))^2=_
    rw [hp]; rfl
  have hH (y : SpatialPoint) : ∑ i, ‖fderiv ℝ (g i) y‖^2=CompactFlatHessian.hessianSquare f y := by
    simp_rw [CompactSupportRellich.norm_sq_clm_eq_sum_apply_single]
    exact Finset.sum_comm
  have hi (i : SpatialIndex) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun y => (g i y-m i)^2) O := continuous_integrableOn_ball c r
      (((hg i).continuous.sub continuous_const).pow 2).continuousOn
  have hj (i : SpatialIndex) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun y => ‖fderiv ℝ (g i) y‖^2) O := continuous_integrableOn_ball c r
      (((hg i).continuous_fderiv (by simp)).norm.pow 2).continuousOn
  have h₁ : (∫ y in O, ‖fderiv ℝ f y-p‖^2) ≤ (P*r)^2*(∫ y in O, CompactFlatHessian.hessianSquare f y) := by
    simp_rw [hsum,←hH]
    rw [integral_finsetSum _ hi,integral_finsetSum _ hj,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => h c r hr (g i) (hg i))
  refine ⟨h₁,?_⟩
  have h₂ := h c r hr v hv
  simp_rw [hDv] at h₂
  have ha (y : SpatialPoint) : f y-(p y+a)=v y-a := by dsimp [v]; ring
  simp_rw [ha]
  change (∫ y in O, (v y-a)^2) ≤ _
  calc _ ≤ (P*r)^2*(∫ y in O, ‖fderiv ℝ f y-p‖^2) := h₂
       _ ≤ (P*r)^2*((P*r)^2*(∫ y in O, CompactFlatHessian.hessianSquare f y)) :=
         mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
       _ = _ := by ring

private theorem integral_lower_of_subset {O A : Set SpatialPoint} (hA : MeasurableSet A) (hAO : A ⊆ O)
    (hfin : volume O ≠ ⊤) {v : SpatialPoint → ℝ} {b : ℝ} (hv : IntegrableOn v O)
    (hv₀ : ∀ y ∈ O, 0 ≤ v y) (hO : MeasurableSet O) (hbound : ∀ y ∈ A, b ≤ v y) :
    volume.real A*b ≤ ∫ y in O, v y := by
  let _ : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset hAO hfin)
  have h := setIntegral_mono_on (integrable_const b) (hv.mono_set hAO) hA hbound
  simp only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at h
  exact h.trans (setIntegral_mono_set hv ((ae_restrict_mem hO).mono hv₀) (ae_of_all _ hAO))

/-- A Lipschitz residual cannot have a large interior value with small
squared integral. The threshold uses the volume of the explicit subball
on which the residual would stay large. -/
theorem sup_le_of_small_residual_energy (c : SpatialPoint) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (v : SpatialPoint → ℝ) (hv : ContDiff ℝ 1 v)
    (hD : ∀ y ∈ ball c r, ‖fderiv ℝ v y‖ ≤ 4) :
    let ρ := min (r/2) (ε/8)
    (∫ y in ball c r, (v y)^2) < volume.real (ball (0 : SpatialPoint) ρ)*(ε/2)^2 →
    ∀ y ∈ closedBall c (r/2), |v y| ≤ ε := by
  intro ρ hsmall x hx
  by_contra! hbad
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ ≤ r/2 := min_le_left _ _
  have hρε : ρ ≤ ε/8 := min_le_right _ _
  have hxO : x ∈ ball c r := closedBall_subset_ball (by linarith : r/2<r) hx
  have hsub : ball x ρ ⊆ ball c r := by
    intro y hy
    apply mem_ball.mpr
    linarith only [dist_triangle y x c,mem_ball.mp hy,mem_closedBall.mp hx,hρr]
  have hbound (y : SpatialPoint) (hy : y ∈ ball x ρ) : (ε/2)^2 ≤ (v y)^2 := by
    have hvd := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hv.differentiable one_ne_zero z)) hD hxO (hsub hy)
    have hn : ‖y-x‖ < ρ := by simpa only [dist_eq_norm] using mem_ball.mp hy
    have hh : |v y-v x| ≤ 4*‖y-x‖ := hvd
    have hx' : |v x| ≤ |v x-v y|+|v y| := by simpa using abs_add_le (v x-v y) (v y)
    rw [abs_sub_comm (v x) (v y)] at hx'
    have hu : ε/2 ≤ |v y| := by linarith only [hx',hh,hbad,hn,hρε]
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hu 2
  have hc := continuous_integrableOn_ball c r (hv.continuous.pow 2).continuousOn
  have hi := integral_lower_of_subset measurableSet_ball hsub measure_ball_ne_top hc (fun _ _ => sq_nonneg _)
    measurableSet_ball hbound
  rw [Measure.addHaar_real_ball_center volume x] at hi
  exact (not_lt_of_ge hi) hsmall

/-- Two Poincaré estimates and a fixed positive mass of near-unit gradients
give a nonzero affine slope and uniform approximation on the half-radius ball. -/
theorem smooth_affine_of_hessian_energy (c : SpatialPoint) {r m ε : ℝ} (hr : 0 < r)
    (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (f : SpatialPoint → ℝ), ContDiff ℝ ∞ f →
      (∀ y ∈ ball c r, ‖fderiv ℝ f y‖ ≤ 3/2) →
      (∃ A : Set SpatialPoint, MeasurableSet A ∧ A ⊆ ball c r ∧ m ≤ volume.real A ∧
        ∀ y ∈ A, 3/4 ≤ ‖fderiv ℝ f y‖) →
      (∫ y in ball c r, CompactFlatHessian.hessianSquare f y) < δ →
      ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ a : ℝ, 1/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 ∧
        ∀ y ∈ closedBall c (r/2), |f y-(p y+a)| ≤ ε := by
  obtain ⟨P,hP,hmean⟩ := smooth_mean_affine_energy
  let ρ := min (r/2) (ε/8)
  let V := volume.real (ball (0 : SpatialPoint) ρ)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ hρ).ne' measure_ball_ne_top
  let δ₁ := (m*(1/4:ℝ)^2)/(P*r)^2
  let δ₂ := (V*(ε/2)^2)/(P*r)^4
  refine ⟨min δ₁ δ₂,lt_min (show 0<δ₁ by dsimp [δ₁]; positivity) (show 0<δ₂ by dsimp [δ₂]; positivity),?_⟩
  intro f hf hnorm hphase henergy
  obtain ⟨A,hA,hAO,hmass,hA'⟩ := hphase
  obtain ⟨p,a,hp,ha⟩ := hmean c r hr f hf
  have hpos : 0 < P*r := mul_pos hP hr
  have hg : (∫ y in ball c r, ‖fderiv ℝ f y-p‖^2) < m*(1/4:ℝ)^2 := by
    have h := (lt_div_iff₀ (sq_pos_of_pos hpos)).mp (lt_min_iff.mp henergy).1
    rw [mul_comm] at h; exact hp.trans_lt h
  have hclose : ∃ y ∈ A, ‖fderiv ℝ f y-p‖ < 1/4 := by
    by_contra! hn
    have hfi : IntegrableOn (fun y => ‖fderiv ℝ f y-p‖^2) (ball c r) := continuous_integrableOn_ball c r
      ((((hf.continuous_fderiv (by simp)).sub (continuous_const (y := p))).norm.pow 2).continuousOn)
    have hi := integral_lower_of_subset hA hAO measure_ball_ne_top hfi (fun _ _ => sq_nonneg _)
      measurableSet_ball (fun y hy => pow_le_pow_left₀ (by norm_num : 0 ≤ (1/4:ℝ)) (hn y hy) 2)
    nlinarith only [hg,hi,hmass]
  obtain ⟨z,hz,hdz⟩ := hclose
  have hgap := abs_norm_sub_norm_le (fderiv ℝ f z) p
  have hg₁ : 1/2 ≤ ‖p‖ := by linarith only [(abs_le.mp hgap).2,hA' z hz,hdz]
  have hg₂ : ‖p‖ ≤ 2 := by linarith only [(abs_le.mp hgap).1,hnorm z (hAO hz),hdz]
  refine ⟨p,a,hg₁,hg₂,?_⟩
  let v := fun y => f y-(p y+a)
  have hv : ContDiff ℝ 1 v := (hf.of_le (by simp)).sub (p.contDiff.add contDiff_const)
  have hder (y) : fderiv ℝ v y=fderiv ℝ f y-p := by
    exact (((hf.differentiable (by simp) y).hasFDerivAt).sub (p.hasFDerivAt.add_const a)).fderiv
  apply sup_le_of_small_residual_energy c hr hε v hv (fun y hy => by
    rw [hder]; exact (norm_sub_le _ _).trans (by linarith only [hnorm y hy,hg₂]))
  have h := (lt_div_iff₀ (pow_pos hpos 4)).mp (lt_min_iff.mp henergy).2
  rw [mul_comm] at h; exact ha.trans_lt h

private theorem hessianSquare_continuousOn {U : Set SpatialPoint} (hU : IsOpen U)
    {f : SpatialPoint → ℝ} (hf : ContDiffOn ℝ 2 f U) : ContinuousOn (CompactFlatHessian.hessianSquare f) U := by
  have h₁ (i : SpatialIndex) : ContDiffOn ℝ 1 (partialD i f) U :=
    (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  apply continuousOn_finsetSum; intro i _
  apply continuousOn_finsetSum; intro j _
  exact (((h₁ j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).pow 2

private theorem hessianSquare_of_second_jet_close (f g : SpatialPoint → ℝ) (y : SpatialPoint)
    {e : ℝ} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (h : ‖fderiv ℝ (fderiv ℝ g) y-fderiv ℝ (fderiv ℝ f) y‖ ≤ e) :
    CompactFlatHessian.hessianSquare g y ≤ 2*CompactFlatHessian.hessianSquare f y+18*e^2 := by
  let D := fderiv ℝ (fderiv ℝ g) y-fderiv ℝ (fderiv ℝ f) y
  have hn (i : SpatialIndex) : ‖spatialDirection i‖=1 := by simp [spatialDirection]
  have he (i j : SpatialIndex) : |partialD i (partialD j g) y-partialD i (partialD j f) y| ≤ e := by
    change |partialDerivative i (partialDerivative j g) y-partialDerivative i (partialDerivative j f) y|≤e
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hg,Elliptic.secondPartial_eq_fderiv_fderiv hf]
    change ‖D (spatialDirection i) (spatialDirection j)‖ ≤ e
    calc _ ≤ ‖D (spatialDirection i)‖*‖spatialDirection j‖ := (D (spatialDirection i)).le_opNorm _
         _ ≤ ‖D‖ := by rw [hn,mul_one]; simpa only [hn,mul_one] using D.le_opNorm (spatialDirection i)
         _ ≤ _ := h
  have hentry (i j : SpatialIndex) : (partialD i (partialD j g) y)^2 ≤
      2*(partialD i (partialD j f) y)^2+2*e^2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
    rw [sq_abs] at hsq
    nlinarith only [hsq,sq_nonneg (partialD i (partialD j g) y-2*partialD i (partialD j f) y)]
  calc _ ≤ ∑ i : SpatialIndex, ∑ j : SpatialIndex, (2*(partialD i (partialD j f) y)^2+2*e^2) :=
         Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))
       _ = _ := by simp only [CompactFlatHessian.hessianSquare,Fin.sum_univ_three]; ring

/-- Local C² version on a chart ball, with a positive-mass Euclidean
near-unit phase. The local function need not have a global C² extension. -/
theorem local_affine_of_hessian_energy (c : SpatialPoint) {r m ε : ℝ} (hr : 0 < r)
    (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (U : Set SpatialPoint), IsOpen U → closedBall c r ⊆ U →
    ∀ (f : SpatialPoint → ℝ), ContDiffOn ℝ 2 f U →
      (∀ y ∈ ball c r, ‖fderiv ℝ f y‖ ≤ 5/4) →
      (∃ A : Set SpatialPoint, MeasurableSet A ∧ A ⊆ ball c r ∧ m ≤ volume.real A ∧
        ∀ y ∈ A, 7/8 ≤ ‖fderiv ℝ f y‖) →
      (∫ y in ball c r, CompactFlatHessian.hessianSquare f y) < δ →
      ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ a : ℝ, 1/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 ∧
        ∀ y ∈ closedBall c (r/2), |f y-(p y+a)| ≤ ε := by
  obtain ⟨D,hD,hsmall⟩ := smooth_affine_of_hessian_energy c hr hm (half_pos hε)
  refine ⟨D/4,by positivity,?_⟩
  intro U hU hclose f hf hDu hphase hE
  obtain ⟨A,hA,hAO,hmass,hnear⟩ := hphase
  let V := volume.real (ball c r)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_ne_top
  let e := min (min (ε/2) (1/8)) (min 1 (D/(36*V)))
  have he : 0 < e := lt_min (lt_min (half_pos hε) (by norm_num)) (lt_min one_pos (by positivity))
  have heε : e ≤ ε/2 := (min_le_left _ _).trans (min_le_left _ _)
  have he₈ : e ≤ 1/8 := (min_le_left _ _).trans (min_le_right _ _)
  have he₁ : e ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have heD : e*(36*V) ≤ D := (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨g,hg,_,_,hjet⟩ := exists_smooth_local_C2_approximation (isCompact_closedBall c r) hU hclose hf he
  have hFg (y : SpatialPoint) (hy : y ∈ ball c r) :
      |‖fderiv ℝ g y‖-‖fderiv ℝ f y‖| ≤ e := (abs_norm_sub_norm_le _ _).trans (hjet y (ball_subset_closedBall hy)).2.1.le
  have hgc := hessianSquare_continuousOn isOpen_univ (hg.contDiffOn.of_le (by simp))
  have hfi := continuous_integrableOn_ball c r ((hessianSquare_continuousOn hU hf).mono hclose)
  have hgi := continuous_integrableOn_ball c r (hgc.mono (subset_univ _))
  have hbound (y : SpatialPoint) (hy : y ∈ ball c r) :
      CompactFlatHessian.hessianSquare g y ≤ 2*CompactFlatHessian.hessianSquare f y+18*e^2 :=
    hessianSquare_of_second_jet_close f g y (hf.contDiffAt (hU.mem_nhds (hclose (ball_subset_closedBall hy))))
      (hg.contDiffAt.of_le (by simp)) (hjet y (ball_subset_closedBall hy)).2.2.le
  let _ : IsFiniteMeasure (volume.restrict (ball c r)) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hb := setIntegral_mono_on hgi ((hfi.const_mul 2).add (integrable_const (18*e^2))) measurableSet_ball hbound
  change _ ≤ ∫ y in ball c r, 2*CompactFlatHessian.hessianSquare f y+18*e^2 at hb
  have hTw : IntegrableOn (fun y => 2*CompactFlatHessian.hessianSquare f y) (ball c r) := hfi.const_mul 2
  rw [integral_add hTw (integrable_const _),integral_const_mul,integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hb
  change (∫ y in ball c r, CompactFlatHessian.hessianSquare g y) ≤ 2*(∫ y in ball c r, CompactFlatHessian.hessianSquare f y)+V*(18*e^2) at hb
  have hsmallG : (∫ y in ball c r, CompactFlatHessian.hessianSquare g y)<D := by
    nlinarith only [hb,hE,heD,mul_nonneg (mul_nonneg hV.le he.le) (sub_nonneg.mpr he₁)]
  obtain ⟨p,a,hp₀,hp₁,hp⟩ := hsmall g hg (fun y hy => by
    linarith only [(abs_le.mp (hFg y hy)).2,hDu y hy,he₈]) ⟨A,hA,hAO,hmass,fun y hy => by
    linarith only [hnear y hy,(abs_le.mp (hFg y (hAO hy))).1,he₈]⟩ hsmallG
  refine ⟨p,a,hp₀,hp₁,?_⟩
  intro y hy
  have hcl : y ∈ closedBall c r := closedBall_subset_closedBall (by linarith) hy
  have herr : |f y-g y| ≤ ε/2 := by rw [abs_sub_comm]; exact (hjet y hcl).1.le.trans heε
  exact (abs_sub_le (f y) (g y) (p y+a)).trans (by linarith only [herr,hp y hy])

open Manifold SmoothCoordinateChart
open scoped Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem continuousAt_sum3 {y : SpatialPoint} {f : SpatialIndex → SpatialPoint → ℝ}
    (h : ∀ i, ContinuousAt (f i) y) : ContinuousAt (fun x => ∑ i, f i x) y := by
  simp only [Fin.sum_univ_three]; exact ((h 0).add (h 1)).add (h 2)

private theorem chart_hessian_energy_continuous {U : Set SpatialPoint}
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (F : M → ℝ)
    (hu : U ⊆ c.chart.target) (hf : ∀ y ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (c.chart.symm y)) :
    ContinuousOn (fun y => data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)) U := by
  intro y hy
  let g := c.metricInCoordinates data
  let f := F ∘ c.chart.symm
  have hg := c.metricInCoordinates_contDiffAt data (hu hy)
  have hdet := (c.metricInCoordinates_posDef data (hu hy)).det_pos.ne'
  have hgi := contDiffAt_tensor_inverse hg hdet
  have hfc := c.scalar_contDiffAt_of_contMDiffAt_two F (hu hy) (hf y hy)
  have hfirst (i : SpatialIndex) : ContDiffAt ℝ 1 (partialDerivative i f) y :=
    (hfc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hsecond (i j : SpatialIndex) : ContinuousAt (partialDerivative i (partialDerivative j f)) y :=
    (((hfirst j).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  have hH (i j : SpatialIndex) : ContinuousAt (fun x => coordinateHessian g f x i j) y :=
    (hsecond i j).sub (continuousAt_sum3 fun k =>
      (contDiffAt_coordinateChristoffel hg hdet k i j).continuousAt.mul (hfirst k).continuousAt)
  have hI (i j : SpatialIndex) : ContinuousAt (fun x => (g x)⁻¹ i j) y :=
    ((tensorEntryMap i j).contDiff.contDiffAt.comp y hgi).continuousAt
  have hT : ContinuousAt (fun x => tensorNormSq g (coordinateHessian g f) x) y := by
    apply continuousAt_sum3; intro i
    apply continuousAt_sum3; intro j
    apply continuousAt_sum3; intro k
    apply continuousAt_sum3; intro l
    exact (((hI i k).mul (hI j l)).mul (hH i j)).mul (hH k l)
  apply hT.continuousWithinAt.congr
  · intro z hz; exact c.hessian_normSquare_eq_coordinate data F (hu hz) (hf z hz)
  · exact c.hessian_normSquare_eq_coordinate data F (hu hy) (hf y hy)

private theorem slope_relative_error {A : SpatialPoint →L[ℝ] SpatialPoint} {v : SpatialPoint}
    (h : ‖A-1‖ ≤ 1/16) : |inner ℝ v (A v)-‖v‖^2| ≤ (1/16)*‖v‖^2 := by
  have heq : inner ℝ v (A v)-‖v‖^2=inner ℝ v ((A-1) v) := by
    simp [inner_sub_right]
  rw [heq]
  calc _ ≤ ‖v‖*‖(A-1) v‖ := abs_real_inner_le_norm _ _
       _ ≤ ‖v‖*(‖A-1‖*‖v‖) := mul_le_mul_of_nonneg_left ((A-1).le_opNorm _) (norm_nonneg _)
       _ ≤ (1/16)*‖v‖^2 := by
         have := mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)
         linarith only [this]

/-- Normalized metric-chart flatness with the actual density-weighted
covariant Hessian norm. The exceptional phase is measured in coordinates.
The threshold is selected from radius, desired error, metric and density
bounds before the chart data, profile and Christoffel errors. -/
theorem chart_affine_of_small_intrinsic_energy [T2Space M] (center : SpatialPoint)
    {r ε G ν : ℝ} (hr : 0 < r) (hε : 0 < ε) (hG : 0 ≤ G) (hν : 0 < ν) :
    ∃ δ > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (F : M → ℝ)
      (U : Set SpatialPoint), IsOpen U → U ⊆ c.chart.target → closedBall center r ⊆ U →
      (∀ y ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (c.chart.symm y)) →
      let f := F ∘ c.chart.symm
      let g := c.metricInCoordinates data
      let q := c.profileSlopeSquareInChart data f
      let O := ball center r
      (∀ y ∈ O, ‖Elliptic.matrixCLM (g y)⁻¹-1‖ ≤ 1/16) →
      (∀ y ∈ O, q y ≤ 1) →
      (∀ y ∈ O, ν ≤ c.volumeDensity data y) →
      (∀ y ∈ O, ∀ i, g y i i ≤ G) →
      (∀ y ∈ O, ∀ k i j, |coordinateChristoffel g y k i j| ≤ δ) →
      (volume.restrict O).real {y | 1/8 ≤ 1-q y} ≤ volume.real O/2 →
      (∫ y in O, c.volumeDensity data y *
          data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)) ≤ δ →
      ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ a : ℝ, 1/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 ∧
        ∀ y ∈ closedBall center (r/2), |f y-(p y+a)| ≤ ε := by
  let vol := volume.real (ball center r)
  have hvol : 0 < vol := ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_ne_top
  obtain ⟨T,hT,hflat⟩ := local_affine_of_hessian_energy center hr (half_pos hvol) hε
  let C := 18*G^2/ν
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := min 1 (T/(2*(C+108*vol+1)))
  have hδ : 0 < δ := lt_min one_pos (div_pos hT (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδT : δ*(2*(C+108*vol+1)) ≤ T := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro c data F U hU hu hclose hreg f g q O hmetric hq hρ hdiag hΓ hphase hE
  have hOU : O ⊆ U := ball_subset_closedBall.trans hclose
  have hf : ContDiffOn ℝ 2 f U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (hu hy) (hreg y hy)).contDiffWithinAt
  have hqa : ContinuousOn q O := fun y hy => (c.profileSlopeSquareInChart_contDiffAt data (hu (hOU hy))
    (hf.contDiffAt (hU.mem_nhds (hOU hy)))).continuousAt.continuousWithinAt
  have hnorm (y : SpatialPoint) : ‖fderiv ℝ f y‖ = ‖gradient f y‖ := by
    rw [← toDual_gradient,LinearIsometryEquiv.norm_map]
  have hrel (y : SpatialPoint) (hy : y ∈ O) : |q y-‖fderiv ℝ f y‖^2| ≤ (1/16)*‖fderiv ℝ f y‖^2 := by
    rw [hnorm]; exact slope_relative_error (hmetric y hy)
  have hupper (y : SpatialPoint) (hy : y ∈ O) : ‖fderiv ℝ f y‖ ≤ 5/4 := by
    by_contra! hbad
    nlinarith only [(abs_le.mp (hrel y hy)).1,hq y hy,pow_lt_pow_left₀ hbad (by norm_num) two_ne_zero]
  let A := O ∩ q ⁻¹' (Ioi (7/8))
  have hA : MeasurableSet A := (hqa.isOpen_inter_preimage isOpen_ball isOpen_Ioi).measurableSet
  have hexc : O \ A = {y | 1/8 ≤ 1-q y} ∩ O := by
    ext y; change (y∈O ∧ ¬(y∈O ∧ 7/8<q y)) ↔ (1/8 ≤ 1-q y ∧ y∈O)
    constructor
    · rintro ⟨ho,hn⟩; exact ⟨by have := not_lt.mp (fun z => hn ⟨ho,z⟩); linarith only [this],ho⟩
    · rintro ⟨hz,ho⟩; exact ⟨ho,fun z => by linarith only [z.2,hz]⟩
  have hm : vol/2 ≤ volume.real A := by
    rw [measureReal_restrict_apply' measurableSet_ball,← hexc,measureReal_sdiff inter_subset_left hA measure_ball_ne_top] at hphase
    change vol-volume.real A ≤ vol/2 at hphase; linarith only [hphase]
  have hnear (y : SpatialPoint) (hy : y ∈ A) : 7/8 ≤ ‖fderiv ℝ f y‖ := by
    have hq₁ : 7/8 < q y := hy.2
    by_contra! hbad
    nlinarith only [(abs_le.mp (hrel y hy.1)).2,hq₁,pow_lt_pow_left₀ hbad (norm_nonneg _) two_ne_zero]
  apply hflat U hU hclose f hf hupper ⟨A,hA,inter_subset_left,hm,hnear⟩
  let H := fun y => data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
  let E := fun y => c.volumeDensity data y*H y
  have hH : ContinuousOn H U := chart_hessian_energy_continuous c data F hu hreg
  have hden : ContinuousOn (c.volumeDensity data) U := fun y hy =>
    (c.volumeDensity_contDiffAt data (hu hy)).continuousAt.continuousWithinAt
  have heint : IntegrableOn E O := continuous_integrableOn_ball center r ((hden.mul hH).mono hclose)
  have hdint := continuous_integrableOn_ball center r ((hessianSquare_continuousOn hU hf).mono hclose)
  let _ : IsFiniteMeasure (volume.restrict O) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hcmp (y : SpatialPoint) (hy : y ∈ O) : CompactFlatHessian.hessianSquare f y ≤ C*E y+108*δ^2 := by
    have H₀ : 0 ≤ H y := data.intrinsicTensorNormSq_nonneg _ _
    have hweight : 18*G^2*H y ≤ C*E y := by
      have h := mul_le_mul_of_nonneg_right (hρ y hy) (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (18:ℝ)) (sq_nonneg G)) H₀)
      dsimp only [C,E]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hν).2
      nlinarith only [h]
    have hgrad : ‖gradient f y‖^2 ≤ (5/4:ℝ)^2 := by rw [←hnorm]; exact pow_le_pow_left₀ (norm_nonneg _) (hupper y hy) 2
    have h := c.hessianSquare_le_intrinsic_add_christoffel data F (hu (hOU hy)) (hreg y (hOU hy)) G δ hG hδ.le (hdiag y hy) (hΓ y hy)
    change CompactFlatHessian.hessianSquare f y ≤ 18*G^2*H y+54*δ^2*‖gradient f y‖^2 at h
    nlinarith only [h,hweight,mul_le_mul_of_nonneg_left hgrad (show 0 ≤ 54*δ^2 by positivity),sq_nonneg δ]
  have hci : IntegrableOn (fun y => C*E y) O := heint.const_mul C
  have hi := setIntegral_mono_on hdint (hci.add (integrable_const (108*δ^2))) measurableSet_ball hcmp
  change (∫ y in O, CompactFlatHessian.hessianSquare f y) ≤ ∫ y in O, C*E y+108*δ^2 at hi
  rw [integral_add hci (integrable_const _),integral_const_mul,integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hi
  change _ ≤ C*(∫ y in O, E y)+vol*(108*δ^2) at hi
  change (∫ y in O, E y) ≤ δ at hE
  nlinarith only [hi,hδT,mul_le_mul_of_nonneg_left hE hC,mul_nonneg (mul_nonneg hvol.le hδ.le) (sub_nonneg.mpr hδ₁),
    mul_nonneg hC hδ.le,mul_nonneg hvol.le hδ.le,hδ]

end JSPPenrose.GradientAffine
