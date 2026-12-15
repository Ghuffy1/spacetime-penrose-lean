module

public import JSPPenrose.NormalizedWeakGradientStep
public import JSPPenrose.UniformCampanatoGeometricBound
public import JSPPenrose.LocalEllipticRestriction
public import JSPPenrose.CampanatoRatioChoice
public import JSPPenrose.CampanatoRMS

/-!
A finite family of actual weak divergence solutions has one geometric
mean-excess bound on every interior center. Its initial bound comes from
the original L2 gradients on the larger ball. The one-step estimate and
the common sequence majorant determine the rate and spatial exponent.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open Campanato CampanatoIteration NonlinearEvans

private theorem geometric_ball_volume (point : SpatialPoint) {radius : ℝ}
    (hradius : 0 < radius) :
    volume.real (ball point radius) = radius ^ 3 * (Real.pi * 4 / 3) := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hradius.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]

private theorem rmsDeviation_congr {measure : Measure SpatialPoint}
    {first second : SpatialPoint → SpatialPoint} (hequal : first =ᵐ[measure] second) :
    rmsDeviation measure first = rmsDeviation measure second := by
  have henergy : deviationEnergy measure first (average measure second) =
      deviationEnergy measure second (average measure second) :=
    integral_congr_ae (hequal.mono fun point hpoint =>
      congrArg (fun v => ‖v - average measure second‖ ^ 2) hpoint)
  unfold rmsDeviation
  rw [average_congr hequal, henergy]

theorem exists_uniform_weak_gradient_geometric_excess
    {I : Type*} [Fintype I] (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (graph : I → H1amb (ball center (2 * radius)))
    (hgraph : ∀ label, graph label ∈ W12 (ball center (2 * radius)))
    (coefficient : TensorField)
    (flux forcing : I → Lp SpatialPoint 2 (volume.restrict (ball center (2 * radius))))
    (forcingField : I → SpatialPoint → SpatialPoint)
    (hforcing : ∀ label, forcing label =ᵐ[volume.restrict (ball center (2 * radius))] forcingField label)
    (hflux : ∀ label, flux label =ᵐ[volume.restrict (ball center (2 * radius))] fun point =>
      Elliptic.matrixCLM (coefficient point)
        (vectorOfClasses (fun index => graph label index.succ) point) - forcing label point)
    (hweak : ∀ label, ∀ test : H01 (ball center (2 * radius)),
      inner ℝ (flux label) (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0)
    (ellipticity matrixBound coefficientHolder forcingHolder exponent : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hcoefficientHolder : 0 ≤ coefficientHolder) (hforcingHolder : 0 ≤ forcingHolder)
    (hexponent : 0 < exponent)
    (hmatrices : ∀ point ∈ ball center (2 * radius),
      (∀ row column, |coefficient point row column| ≤ matrixBound) ∧
      (∀ row column, |coefficient point row column - (1 : CovariantTensor) row column| ≤ 1 / 6) ∧
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM (coefficient point) vector) vector) ∧
      ‖Elliptic.matrixCLM (coefficient point)‖ ≤ matrixBound ∧
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hcoefficientOscillation : ∀ first ∈ ball center (2 * radius), ∀ second ∈ ball center (2 * radius),
      ‖Elliptic.matrixCLM (coefficient first) - Elliptic.matrixCLM (coefficient second)‖ ≤
        coefficientHolder * dist first second ^ exponent)
    (hforcingOscillation : ∀ label, ∀ first ∈ ball center (2 * radius), ∀ second ∈ ball center (2 * radius),
      ‖forcingField label first - forcingField label second‖ ≤
        forcingHolder * dist first second ^ exponent) :
    ∃ scale > (0 : ℝ), scale < 1 ∧ ∃ rate > (0 : ℝ), rate < 1 ∧
      ∃ holderExponent > (0 : ℝ), scale ^ holderExponent = rate ∧ ∃ bound ≥ (0 : ℝ),
        ∀ label, ∀ point ∈ ball center radius, ∀ index : ℕ,
          rmsDeviation (volume.restrict (ball point (radius * scale ^ index)))
            (vectorOfClasses (fun direction => graph label direction.succ)) ≤ bound * rate ^ index := by
  classical
  let domain := ball center (2 * radius)
  let gradient := fun label => vectorOfClasses (fun direction => graph label direction.succ)
  obtain ⟨constant, hconstant, hstep⟩ :=
    exists_normalized_weak_gradient_excess_step ellipticity matrixBound hellipticity hmatrixBound
  let ratio := campanatoRatio constant
  let scale := ratio / 2048
  let factor := constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)
  have hratio : 0 < ratio := campanatoRatio_positive constant hconstant
  have hratioSmall : ratio < 1 / 2 := campanatoRatio_lt_half constant hconstant
  have hscale : 0 < scale := div_pos hratio (by norm_num)
  have hscaleSmall : scale < 1 := by dsimp only [scale]; linarith
  have hfactor : 0 ≤ factor := by dsimp only [factor]; positivity
  have habsorption : 4 * factor / scale ^ 3 ≤ (1 / 4 : ℝ) := by
    have hold : (4 * factor) * (((ratio / 8192) ^ 3)⁻¹) ≤ (1 / 4 : ℝ) := by
      simpa only [factor, ratio, mul_assoc] using campanatoRatio_absorption constant hconstant
    have hid : 4 * factor / scale ^ 3 =
        ((4 * factor) * (((ratio / 8192) ^ 3)⁻¹)) / 64 := by
      dsimp only [scale]
      field_simp [hratio.ne'] <;> ring
    rw [hid]
    linarith
  let perturbation := Real.sqrt (2 * ellipticity⁻¹ ^ 2 * (4 * factor + 2) / scale ^ 3)
  have hperturbation : 0 ≤ perturbation := Real.sqrt_nonneg _
  have hperturbationSq : perturbation ^ 2 =
      2 * ellipticity⁻¹ ^ 2 * (4 * factor + 2) / scale ^ 3 := by
    apply Real.sq_sqrt
    positivity
  let meanGrowth := Real.sqrt ((scale ^ 3)⁻¹)
  have hmeanGrowth : 0 ≤ meanGrowth := Real.sqrt_nonneg _
  let radii := fun index : ℕ => radius * scale ^ index
  have hradii (index : ℕ) : 0 < radii index := mul_pos hradius (pow_pos hscale index)
  have hradiiLe (index : ℕ) : radii index ≤ radius := by
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (n := index) hscale.le hscaleSmall.le) hradius.le).trans_eq
      (mul_one radius)
  have hradiiSucc (index : ℕ) : radii (index + 1) = radii index * scale := by
    dsimp only [radii]
    rw [pow_succ]
    ring
  have hsubset (point : SpatialPoint) (hp : point ∈ ball center radius) (index : ℕ) :
      ball point (radii index) ⊆ domain := by
    apply ball_subset_ball'
    have hd : dist point center < radius := hp
    change radii index + dist point center ≤ 2 * radius
    linarith [hradiiLe index]
  have hmem (label : I) (point : SpatialPoint) (hp : point ∈ ball center radius) (index : ℕ) :
      MemLp (gradient label) 2 (volume.restrict (ball point (radii index))) :=
    (Lp.memLp (gradient label)).mono_measure (Measure.restrict_mono (hsubset point hp index) le_rfl)
  let error := fun (label : I × ball center radius) (index : ℕ) =>
    rmsDeviation (volume.restrict (ball label.2.1 (radii index))) (gradient label.1)
  let mean := fun (label : I × ball center radius) (index : ℕ) =>
    ‖average (volume.restrict (ball label.2.1 (radii index))) (gradient label.1)‖
  let energy := ∑ label : I, ‖gradient label‖ ^ 2
  let initialBound := Real.sqrt (energy / volume.real (ball center radius))
  have henergy : 0 ≤ energy := Finset.sum_nonneg fun label _ => sq_nonneg _
  have hvolume : 0 < volume.real (ball center radius) := by
    rw [geometric_ball_volume center hradius]
    positivity
  have hinitial (label : I × ball center radius) : error label 0 ≤ initialBound ∧ mean label 0 ≤ initialBound := by
    let measure := volume.restrict (ball label.2.1 radius)
    letI : IsFiniteMeasure measure := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    have hv : measure.real univ = volume.real (ball center radius) := by
      simp only [measure, measureReal_restrict_apply_univ]
      rw [geometric_ball_volume _ hradius, geometric_ball_volume _ hradius]
    have hnorm : (∫ point in domain, ‖gradient label.1 point‖ ^ 2) = ‖gradient label.1‖ ^ 2 := by
      calc
        _ = ∫ point in domain, inner ℝ (gradient label.1 point) (gradient label.1 point) :=
          integral_congr_ae (Eventually.of_forall fun point => (real_inner_self_eq_norm_sq _).symm)
        _ = inner ℝ (gradient label.1) (gradient label.1) := (L2.inner_def _ _).symm
        _ = _ := real_inner_self_eq_norm_sq _
    have hsquare := (memLp_two_iff_integrable_sq_norm (Lp.memLp (gradient label.1)).aestronglyMeasurable).mp
      (Lp.memLp (gradient label.1))
    have hlower : (∫ point, ‖gradient label.1 point‖ ^ 2 ∂measure) ≤ energy := by
      calc
        _ ≤ ∫ point in domain, ‖gradient label.1 point‖ ^ 2 :=
          setIntegral_mono_set hsquare (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall fun point hp => hsubset label.2.1 label.2.2 0 (by simpa only [radii, pow_zero, mul_one] using hp))
        _ = ‖gradient label.1‖ ^ 2 := hnorm
        _ ≤ energy := Finset.single_le_sum (fun other _ => sq_nonneg ‖gradient other‖) (Finset.mem_univ label.1)
    have hdecomposition := normalized_energy_decomposition measure (gradient label.1)
      (by simpa only [radii, pow_zero, mul_one, measure] using hmem label.1 label.2.1 label.2.2 0)
      (by rw [hv]; exact hvolume)
    have hnormalized : error label 0 ^ 2 + mean label 0 ^ 2 ≤ energy / volume.real (ball center radius) := by
      have hestimate : rmsDeviation measure (gradient label.1) ^ 2 +
          ‖average measure (gradient label.1)‖ ^ 2 ≤ energy / volume.real (ball center radius) := by
        rw [← hdecomposition, hv]
        exact div_le_div_of_nonneg_right hlower hvolume.le
      simpa only [error, mean, radii, pow_zero, mul_one, measure] using hestimate
    have hroot : initialBound ^ 2 = energy / volume.real (ball center radius) :=
      Real.sq_sqrt (div_nonneg henergy hvolume.le)
    constructor
    · apply (sq_le_sq₀ (rmsDeviation_nonnegative _ _) (Real.sqrt_nonneg _)).mp
      nlinarith [hnormalized, sq_nonneg (mean label 0)]
    · apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      nlinarith [hnormalized, sq_nonneg (error label 0)]
  have herrorStep (label : I × ball center radius) (index : ℕ) :
      error label (index + 1) ≤ (1 / 2 : ℝ) * error label index +
        perturbation * (radius * scale ^ index) ^ exponent *
          (forcingHolder + coefficientHolder * (mean label index + error label index)) := by
    let point := label.2.1
    let r := radii index
    let outer := volume.restrict (ball point r)
    have hp : point ∈ domain := (ball_subset_ball (by linarith : radius ≤ 2 * radius)) label.2.2
    have hinside := hsubset point label.2.2 index
    obtain ⟨restricted, localFlux, localForcing, hrestricted, hcomponents, hlocalForcing,
      _, _, hlocalFlux, hlocalWeak⟩ := exists_restricted_elliptic_equation
        isOpen_ball.measurableSet isOpen_ball.measurableSet hinside (graph label.1) (hgraph label.1)
        (fun point => Elliptic.matrixCLM (coefficient point)) (flux label.1) (forcing label.1)
        ellipticity matrixBound
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp => (hmatrices point hp).2.2.1)
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp => (hmatrices point hp).2.2.2.1)
        (hflux label.1) (hweak label.1)
    have hgrad : vectorOfClasses (fun direction => restricted direction.succ)
        =ᵐ[outer] gradient label.1 := by
      filter_upwards [vectorOfClasses_ae (fun direction => restricted direction.succ),
        ae_restrict_of_ae_restrict_of_subset hinside (vectorOfClasses_ae (fun direction => graph label.1 direction.succ)),
        ae_all_iff.mpr (fun direction : SpatialIndex => hcomponents direction.succ)] with point hfirst hsecond hcomp
      rw [hfirst, hsecond]
      ext direction
      exact hcomp direction
    have hforcingAE := Filter.EventuallyEq.trans hlocalForcing
      (ae_restrict_of_ae_restrict_of_subset hinside (hforcing label.1))
    have hc : ∀ᵐ other ∂outer, ‖Elliptic.matrixCLM (coefficient point) - Elliptic.matrixCLM (coefficient other)‖ ≤
        coefficientHolder * r ^ exponent := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with other ho
      exact (hcoefficientOscillation point hp other (hinside ho)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (by simpa only [dist_comm] using ho.le) hexponent.le) hcoefficientHolder)
    have hf : ∀ᵐ other ∂outer, ‖localForcing other - forcingField label.1 point‖ ≤ forcingHolder * r ^ exponent := by
      filter_upwards [hforcingAE, ae_restrict_mem isOpen_ball.measurableSet] with other he ho
      rw [he]
      exact (hforcingOscillation label.1 other (hinside ho) point hp).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg ho.le hexponent.le) hforcingHolder)
    have hs := hstep (coefficient point) (hmatrices point hp).1 (hmatrices point hp).2.1
      (hmatrices point hp).2.2.1 (hmatrices point hp).2.2.2.1 (hmatrices point hp).2.2.2.2
      point (hradii index) restricted hrestricted (fun point => Elliptic.matrixCLM (coefficient point))
      localFlux localForcing hlocalFlux hlocalWeak coefficientHolder forcingHolder exponent
      hcoefficientHolder hforcingHolder hc (forcingField label.1 point) hf hratio hratioSmall
    have hgradInner := ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (show r * scale ≤ r by nlinarith [hradii index])) hgrad
    change rmsDeviation (volume.restrict (ball point (r * scale)))
        (vectorOfClasses (fun direction => restricted direction.succ)) ^ 2 ≤
      (4 * factor / scale ^ 3) * rmsDeviation outer (vectorOfClasses (fun direction => restricted direction.succ)) ^ 2 +
        (2 * ellipticity⁻¹ ^ 2 * (4 * factor + 2) / scale ^ 3) * r ^ (2 * exponent) *
          (coefficientHolder ^ 2 * (rmsDeviation outer (vectorOfClasses (fun direction => restricted direction.succ)) ^ 2 +
            ‖average outer (vectorOfClasses (fun direction => restricted direction.succ))‖ ^ 2) + forcingHolder ^ 2) at hs
    rw [rmsDeviation_congr hgradInner, rmsDeviation_congr hgrad, average_congr hgrad] at hs
    have hpower : r ^ (2 * exponent) = (r ^ exponent) ^ 2 := by
      rw [mul_comm (2 : ℝ) exponent]
      exact Real.rpow_mul_natCast (hradii index).le exponent 2
    have hsquare : error label (index + 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 * error label index ^ 2 +
        perturbation ^ 2 * (r ^ exponent) ^ 2 *
          (forcingHolder ^ 2 + coefficientHolder ^ 2 * (mean label index ^ 2 + error label index ^ 2)) := by
      change rmsDeviation (volume.restrict (ball point (radii (index + 1)))) (gradient label.1) ^ 2 ≤ _
      rw [hradiiSucc]
      calc
        _ ≤ (4 * factor / scale ^ 3) * error label index ^ 2 +
            (2 * ellipticity⁻¹ ^ 2 * (4 * factor + 2) / scale ^ 3) * r ^ (2 * exponent) *
              (coefficientHolder ^ 2 * (error label index ^ 2 + mean label index ^ 2) + forcingHolder ^ 2) := hs
        _ ≤ (1 / 4 : ℝ) * error label index ^ 2 +
            (2 * ellipticity⁻¹ ^ 2 * (4 * factor + 2) / scale ^ 3) * r ^ (2 * exponent) *
              (coefficientHolder ^ 2 * (error label index ^ 2 + mean label index ^ 2) + forcingHolder ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right habsorption (sq_nonneg _)) le_rfl
        _ = _ := by rw [hperturbationSq, hpower]; ring
    exact error_le_of_squared_recurrence (rmsDeviation_nonnegative _ _) (rmsDeviation_nonnegative _ _)
      (norm_nonneg _) hforcingHolder hcoefficientHolder (by norm_num) hperturbation
      (Real.rpow_nonneg (hradii index).le exponent) hsquare
  have hmeanStep (label : I × ball center radius) (index : ℕ) :
      mean label (index + 1) ≤ mean label index + meanGrowth * error label index := by
    let point := label.2.1
    let r := radii index
    let outer := volume.restrict (ball point r)
    let innerMeasure := volume.restrict (ball point (scale * r))
    letI : IsFiniteMeasure outer := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    letI : IsFiniteMeasure innerMeasure := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    have ho : 0 < outer.real univ := by
      change 0 < (volume.restrict (ball point r)).real univ
      rw [measureReal_restrict_apply_univ, geometric_ball_volume point (hradii index)]
      positivity
    have hi : 0 < innerMeasure.real univ := by
      change 0 < (volume.restrict (ball point (scale * r))).real univ
      rw [measureReal_restrict_apply_univ, geometric_ball_volume point (mul_pos hscale (hradii index))]
      positivity
    have hvol : outer.real univ = meanGrowth ^ 2 * innerMeasure.real univ := by
      simp only [outer, innerMeasure, measureReal_restrict_apply_univ]
      rw [geometric_ball_volume point (hradii index), geometric_ball_volume point (mul_pos hscale (hradii index))]
      dsimp only [meanGrowth]
      rw [Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hscale.le 3))]
      field_simp [hscale.ne'] <;> ring
    have hincrement := nested_mean_increment_of_measure_ratio volume
      (ball_subset_ball (show scale * r ≤ r by nlinarith [hradii index])) (gradient label.1)
      (hmem label.1 point label.2.2 index) hi ho meanGrowth hmeanGrowth hvol
    have htriangle := norm_add_le
      (average innerMeasure (gradient label.1) - average outer (gradient label.1))
      (average outer (gradient label.1))
    rw [sub_add_cancel] at htriangle
    change ‖average (volume.restrict (ball point (radii (index + 1)))) (gradient label.1)‖ ≤ _
    rw [hradiiSucc, mul_comm (radii index) scale]
    exact htriangle.trans (by linarith [hincrement])
  obtain ⟨rate, hrate, hrateSmall, holderExponent, hholderExponent, hrateExponent, bound, hbound, hdecay⟩ :=
    exists_uniform_geometric_error_bound error mean (1 / 2) perturbation meanGrowth forcingHolder
      coefficientHolder radius scale exponent initialBound
      (fun label index => rmsDeviation_nonnegative _ _) (fun label index => norm_nonneg _)
      (by norm_num) (by norm_num) hperturbation hmeanGrowth hforcingHolder hcoefficientHolder
      hradius.le hscale hscaleSmall hexponent (Real.sqrt_nonneg _)
      (fun label => (hinitial label).1) (fun label => (hinitial label).2) herrorStep hmeanStep
  exact ⟨scale, hscale, hscaleSmall, rate, hrate, hrateSmall, holderExponent, hholderExponent,
    hrateExponent, bound, hbound, fun label point hp index => hdecay ⟨label, point, hp⟩ index⟩

end

end JSPPenrose.CompactFlatHessian
