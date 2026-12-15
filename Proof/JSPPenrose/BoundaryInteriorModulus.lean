module
public import LocalCordes
public import JSPPenrose.ScalarH3FirstJetBound
import all ProofAffine.GradientAffine

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.CompactFlatHessian
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff ENNReal NNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity

private theorem component_norm_budget (center : SpatialPoint) {R : ℝ}
    (g S : SpatialPoint → ℝ) (hg : ContinuousOn g (closedBall center R))
    (hS : ContinuousOn S (closedBall center R)) (hpoint : ∀ x ∈ closedBall center R, g x^2 ≤ S x)
    {D : ℝ} (_hD : 0 ≤ D) (hbudget : (∫ x in closedBall center R, S x) ≤ D) :
    MemLp g 2 (volume.restrict (ball center R)) ∧
    eLpNorm g 2 (volume.restrict (ball center R)) ≤ ENNReal.ofReal (Real.sqrt D) := by
  let I := closedBall center R
  have hg2 : IntegrableOn (fun x => g x^2) I := (hg.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hm : MemLp g 2 (volume.restrict I) :=
    (memLp_two_iff_integrable_sq (hg.aestronglyMeasurable measurableSet_closedBall)).mpr hg2
  have hi : (∫ x in I, g x^2) ≤ D :=
    (setIntegral_mono_on hg2 (hS.integrableOn_compact (isCompact_closedBall _ _)) measurableSet_closedBall hpoint).trans hbudget
  have hnorm : lpNorm g 2 (volume.restrict I) = (∫ x in I, g x^2) ^ (1/2:ℝ) := by
    simpa only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_ofNat,sq_abs,one_div] using
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠⊤) hm.aestronglyMeasurable
  refine ⟨hm.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl),?_⟩
  apply (eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans
  rw [← ofReal_lpNorm hm,hnorm, ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hi)

/-- A uniform interior value modulus for the actual scalar follows from its classical
energy budgets on the larger closed ball. There is no pointwise gradient input. -/
theorem local_value_holder_from_energies (center : SpatialPoint) {r R H D : ℝ}
    (hr : 0 < r) (hrR : r < R) (hH : 0 ≤ H) (hD : 0 ≤ D) :
    ∃ C : ℝ≥0, ∀ (u : SpatialPoint → ℝ) (U : Set SpatialPoint), IsOpen U →
      closedBall center R ⊆ U → ContDiffOn ℝ 2 u U →
      (∫ x in closedBall center R, hessianSquare u x) ≤ H →
      (∫ x in closedBall center R, ‖gradient u x‖^2) ≤ D →
      HolderOnWith C (1/2:ℝ≥0) u (ball center r) := by
  let T : ℝ≥0 := ⟨max (Real.sqrt D) (Real.sqrt H), (Real.sqrt_nonneg _).trans (le_max_left _ _)⟩
  obtain ⟨C,hC⟩ := exists_uniform_holder_on_ball_of_second_weak_derivatives center hr hrR
  refine ⟨C*T,?_⟩
  intro u U hU hI hu hhess hgrad
  have hO := ball_subset_closedBall.trans hI
  have hpart (i) : ContDiffOn ℝ 1 (partialD i u) U := by
    intro x hx
    exact (((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).contDiffWithinAt
  have hboth (i j) : ContinuousOn (partialD j (partialD i u)) U := by
    intro x hx
    exact (((hpart i).contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 0) (by norm_num) |>.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have hgradc : ContinuousOn (fun x => ‖gradient u x‖^2) (closedBall center R) := by
    simp only [gradient,LinearIsometryEquiv.norm_map]
    exact ((hu.continuousOn_fderiv_of_isOpen hU (by norm_num)).norm.pow 2).mono hI
  have hfirst (i) := component_norm_budget center (partialD i u) _ ((hpart i).continuousOn.mono hI) hgradc
    (fun x _ => by
      rw [←sq_abs (partialD i u x)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (show |partialD i u x| ≤ ‖gradient u x‖ by
        simpa only [Real.norm_eq_abs,gradient_coordinate_apply,←partialD_eq_partialDerivative] using
          (PiLp.norm_apply_le (gradient u x) i))) hD hgrad
  have hentry (i j : SpatialIndex) (x : SpatialPoint) : partialD j (partialD i u) x ^ 2 ≤ hessianSquare u x := by
    let H := fun (a b : SpatialIndex) => partialD a (partialD b u) x
    calc H j i^2 ≤ ∑ b : SpatialIndex, H j b^2 :=
             Finset.single_le_sum (fun b _ => sq_nonneg (H j b)) (Finset.mem_univ i)
         _ ≤ ∑ a : SpatialIndex, ∑ b : SpatialIndex, H a b^2 :=
             Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (H a b)) (Finset.mem_univ j)
  have hsecond (i j) := component_norm_budget center (partialD j (partialD i u)) _
    ((hboth i j).mono hI) ((GradientAffine.hessianSquare_continuousOn hU hu).mono hI)
    (fun x _ => hentry i j x) hH hhess
  have hum : MemLp u 2 (volume.restrict (closedBall center R)) :=
    (memLp_two_iff_integrable_sq ((hu.continuousOn.mono hI).aestronglyMeasurable measurableSet_closedBall)).mpr
    (((hu.continuousOn.mono hI).pow 2).integrableOn_compact (isCompact_closedBall _ _))
  apply hC u (fun i => partialD i u) (fun i j => partialD j (partialD i u))
    (hu.continuousOn.mono hO) (hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball ((hu.of_le (by norm_num)).mono hO))
    (fun i => hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball ((hpart i).mono hO))
    (hum.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl))
    (fun i => (hfirst i).1) (fun i j => (hsecond i j).1) T
  · intro i
    exact (hfirst i).2.trans (by exact_mod_cast (le_max_left (Real.sqrt D) (Real.sqrt H)))
  · intro i j
    exact (hsecond i j).2.trans (by exact_mod_cast (le_max_right (Real.sqrt D) (Real.sqrt H)))

/-- A single neighborhood of the positive-side reference point works simultaneously
for every normalized field obeying the stated Cordes, forcing, and value bounds. -/
theorem cordes_interior_persistence_radius (center : SpatialPoint) (matrixBound defect : ℝ)
    (hM : 0 ≤ matrixBound) (hd : 0 ≤ defect) (hd' : defect < 1) :
    ∃ a > (0:ℝ), a ≤ 1/32 ∧ ∀ (A : TensorField) (u : SpatialPoint → ℝ)
      (U : Set SpatialPoint), IsOpen U → closedBall center (1/8) ⊆ U → ContDiffOn ℝ 2 u U →
      (∀ i j, AEStronglyMeasurable (fun x => A x i j) volume) →
      (∀ i j, ContinuousOn (fun x => A x i j) (closedBall center (1/8))) →
      (∀ x ∈ closedBall center (1/8), |u x| ≤ 1) →
      (∀ x ∈ closedBall center (1/8), |principalValue A u x| ≤ 1) →
      (∀ x ∈ closedBall center (1/8), (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (A x i j-(1:CovariantTensor) i j)^2) ≤ defect^2) →
      (∀ x ∈ closedBall center (1/8), ∀ i j, |A x i j| ≤ matrixBound) →
      ∀ x ∈ closedBall center a, |u x-u center| ≤ 1/16 := by
  obtain ⟨H,hH,D,hD,hEn⟩ := local_cordes_energies matrixBound defect hM hd hd' center
    (r:=1/16) (R:=1/8) (amplitude:=1) (sourceBound:=1) (by norm_num) (by norm_num) zero_le_one zero_le_one
  obtain ⟨C,hhold⟩ := local_value_holder_from_energies center (r:=1/24) (R:=1/16)
    (by norm_num) (by norm_num) hH hD
  let t : ℝ := 1/(16*((C:ℝ)+1))
  have ht : 0 < t := by dsimp [t]; positivity
  let a := min (1/32:ℝ) (t^2)
  refine ⟨a,lt_min (by norm_num) (sq_pos_of_pos ht),min_le_left _ _,?_⟩
  intro A u U hU hI hu hmeas hAc hub hsrc hdef hentries x hx
  obtain ⟨hh,hg⟩ := hEn A u U hU hI hu hmeas hAc hub hsrc hdef hentries
  have hhld := hhold u U hU ((closedBall_subset_closedBall (by norm_num)).trans hI) hu hh hg
  have hx' : dist x center ≤ a := hx
  have hxo : x ∈ ball center (1/24) := hx'.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hv := hhld.dist_le hxo (mem_ball_self (by norm_num))
  have hv' : |u x-u center| ≤ (C:ℝ)*Real.sqrt (dist x center) := by
    simpa only [Real.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,←Real.sqrt_eq_rpow] using hv
  have hs : Real.sqrt (dist x center) ≤ t := by
    simpa [Real.sqrt_sq ht.le] using Real.sqrt_le_sqrt (hx'.trans (min_le_right _ _))
  calc |u x-u center| ≤ (C:ℝ)*t := hv'.trans (mul_le_mul_of_nonneg_left hs C.coe_nonneg)
       _ ≤ ((C:ℝ)+1)*t := mul_le_mul_of_nonneg_right (by linarith) ht.le
       _ = 1/16 := by dsimp [t]; field_simp [show (C:ℝ)+1 ≠ 0 by positivity]

end JSPPenrose.CompactFlatHessian
