/-
Some reflection and integral proofs are adapted from EllipticPdes,
copyright (c) 2026 Alejandro Soto Franco, under the Apache 2.0 license.
Source revision c47acceaf985f59e1cf3257ffea077a73ea99dae.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
Coordinate reflection algebra and homogeneous conormal weak equations.
This draft imports Mathlib directly and has no EllipticPdes dependency.
The source functions are integrable on the upper half-space. Localized
fluxes can be used by extending them by zero outside their coordinate
patch. Test functions have compact support in a reflection-invariant
domain and may meet the flat boundary.

The matrix, flux, and weak-form identities retain the correct signs.
The Lipschitz extension statements retain their explicit interface
vanishing hypotheses. Uniform elliptic regularity estimates remain open.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace JSPPenrose.NeumannReflection

variable {dimension : ℕ}

abbrev CoordinateSpace (dimension : ℕ) := EuclideanSpace ℝ (Fin dimension)

def reflectionSign (normal index : Fin dimension) : ℝ :=
  if index = normal then -1 else 1

theorem reflectionSign_mul_self (normal index : Fin dimension) :
    reflectionSign normal index * reflectionSign normal index = 1 := by
  simp only [reflectionSign]
  split <;> norm_num

theorem abs_reflectionSign (normal index : Fin dimension) :
    |reflectionSign normal index| = 1 := by
  simp only [reflectionSign]
  split <;> norm_num

def reflection (normal : Fin dimension) :
    CoordinateSpace dimension ≃ₗᵢ[ℝ] CoordinateSpace dimension :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun index => if index = normal then LinearIsometryEquiv.neg ℝ
      else LinearIsometryEquiv.refl ℝ ℝ)

@[simp] theorem reflection_apply (normal : Fin dimension)
    (point : CoordinateSpace dimension) (index : Fin dimension) :
    reflection normal point index = reflectionSign normal index * point index := by
  rw [reflection, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply, reflectionSign]
  split <;> simp

theorem reflection_apply_normal (normal : Fin dimension) (point : CoordinateSpace dimension) :
    reflection normal point normal = -point normal := by
  simp [reflectionSign]

@[simp] theorem reflection_involutive (normal : Fin dimension) (point : CoordinateSpace dimension) :
    reflection normal (reflection normal point) = point := by
  ext index
  rw [reflection_apply, reflection_apply, ← mul_assoc, reflectionSign_mul_self, one_mul]

def upperHalfSpace (normal : Fin dimension) : Set (CoordinateSpace dimension) :=
  {point | 0 < point normal}

def lowerHalfSpace (normal : Fin dimension) : Set (CoordinateSpace dimension) :=
  {point | point normal < 0}

theorem measurableSet_upperHalfSpace (normal : Fin dimension) :
    MeasurableSet (upperHalfSpace normal) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).measurableSet

theorem measurableSet_lowerHalfSpace (normal : Fin dimension) :
    MeasurableSet (lowerHalfSpace normal) :=
  (isOpen_lt (EuclideanSpace.proj normal).continuous continuous_const).measurableSet

theorem volume_interface (normal : Fin dimension) :
    volume {point : CoordinateSpace dimension | point normal = 0} = 0 := by
  have hset : {point : CoordinateSpace dimension | point normal = 0} =
      (LinearMap.ker ((EuclideanSpace.proj normal : CoordinateSpace dimension →L[ℝ] ℝ).toLinearMap) : Set _) := by
    ext point
    rfl
  rw [hset]
  apply Measure.addHaar_submodule volume (LinearMap.ker
    ((EuclideanSpace.proj normal : CoordinateSpace dimension →L[ℝ] ℝ).toLinearMap))
  intro hkernel
  have hzero := LinearMap.ker_eq_top.mp hkernel
  have hvalue := DFunLike.congr_fun hzero (EuclideanSpace.single normal (1 : ℝ))
  simp at hvalue

theorem univ_ae_eq_union (normal : Fin dimension) :
    (Set.univ : Set (CoordinateSpace dimension)) =ᵐ[volume]
      upperHalfSpace normal ∪ lowerHalfSpace normal := by
  refine MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun point hpoint => ?_) (volume_interface normal), by simp⟩
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union,
    upperHalfSpace, lowerHalfSpace, Set.mem_ofPred_eq, not_or, not_lt] at hpoint
  exact le_antisymm hpoint.1 hpoint.2

theorem disjoint_halfSpaces (normal : Fin dimension) :
    Disjoint (upperHalfSpace normal) (lowerHalfSpace normal) := by
  apply Set.disjoint_left.mpr
  intro point hupper hlower
  change 0 < point normal at hupper
  change point normal < 0 at hlower
  exact (lt_trans hupper hlower).false

theorem integral_split_interface (normal : Fin dimension)
    {function : CoordinateSpace dimension → ℝ}
    (hupper : IntegrableOn function (upperHalfSpace normal) volume)
    (hlower : IntegrableOn function (lowerHalfSpace normal) volume) :
    ∫ point, function point = (∫ point in upperHalfSpace normal, function point) +
      ∫ point in lowerHalfSpace normal, function point := by
  rw [← setIntegral_univ, setIntegral_congr_set (univ_ae_eq_union normal),
    setIntegral_union (disjoint_halfSpaces normal) (measurableSet_lowerHalfSpace normal)
      hupper hlower]

theorem preimage_reflection_lower (normal : Fin dimension) :
    reflection normal ⁻¹' lowerHalfSpace normal = upperHalfSpace normal := by
  ext point
  simp only [Set.mem_preimage, lowerHalfSpace, upperHalfSpace, Set.mem_ofPred_eq,
    reflection_apply_normal, neg_lt_zero]

theorem preimage_reflection_upper (normal : Fin dimension) :
    reflection normal ⁻¹' upperHalfSpace normal = lowerHalfSpace normal := by
  ext point
  simp only [Set.mem_preimage, lowerHalfSpace, upperHalfSpace, Set.mem_ofPred_eq,
    reflection_apply_normal, neg_pos]

theorem integral_lower_reflected (normal : Fin dimension)
    (function : CoordinateSpace dimension → ℝ) :
    ∫ point in lowerHalfSpace normal, function point =
      ∫ point in upperHalfSpace normal, function (reflection normal point) := by
  have h := (reflection normal).measurePreserving.setIntegral_preimage_emb
    (reflection normal).toHomeomorph.measurableEmbedding function (lowerHalfSpace normal)
  rw [preimage_reflection_lower] at h
  exact h.symm

theorem measurePreserving_reflection_lower (normal : Fin dimension) :
    MeasurePreserving (reflection normal) (volume.restrict (lowerHalfSpace normal))
      (volume.restrict (upperHalfSpace normal)) := by
  have h := (reflection normal).measurePreserving.restrict_preimage_emb
    (reflection normal).toHomeomorph.measurableEmbedding (upperHalfSpace normal)
  rwa [preimage_reflection_upper] at h

def signedExtension (normal : Fin dimension) (sign : ℝ)
    (function : CoordinateSpace dimension → ℝ) (point : CoordinateSpace dimension) : ℝ :=
  if 0 ≤ point normal then function point else sign * function (reflection normal point)

theorem signedExtension_of_nonneg (normal : Fin dimension) (sign : ℝ)
    (function : CoordinateSpace dimension → ℝ) {point : CoordinateSpace dimension}
    (hpoint : 0 ≤ point normal) :
    signedExtension normal sign function point = function point := by
  simp only [signedExtension, ite_eq_left hpoint]

theorem signedExtension_of_neg (normal : Fin dimension) (sign : ℝ)
    (function : CoordinateSpace dimension → ℝ) {point : CoordinateSpace dimension}
    (hpoint : point normal < 0) :
    signedExtension normal sign function point = sign * function (reflection normal point) := by
  simp only [signedExtension, ite_eq_right (not_le.mpr hpoint)]

theorem signedExtension_reflection (normal : Fin dimension) (sign : ℝ)
    (function : CoordinateSpace dimension → ℝ) {point : CoordinateSpace dimension}
    (hpoint : point ∈ upperHalfSpace normal) :
    signedExtension normal sign function (reflection normal point) = sign * function point := by
  have hnegative : (reflection normal point) normal < 0 := by
    rw [reflection_apply_normal]
    exact neg_lt_zero.mpr hpoint
  rw [signedExtension_of_neg normal sign function hnegative, reflection_involutive]

theorem signedExtension_ae_eq (normal : Fin dimension) (sign : ℝ)
    (function : CoordinateSpace dimension → ℝ) :
    signedExtension normal sign function =ᵐ[volume] fun point =>
      (upperHalfSpace normal).indicator function point +
        (lowerHalfSpace normal).indicator
          (fun other => sign * function (reflection normal other)) point := by
  refine measure_mono_null (fun point hpoint => ?_) (volume_interface normal)
  by_contra hne
  refine hpoint ?_
  rcases lt_or_gt_of_ne hne with hnegative | hpositive
  · have hlower : point ∈ lowerHalfSpace normal := hnegative
    have hnotupper : point ∉ upperHalfSpace normal := fun h => (h.trans hnegative).false
    simp [signedExtension_of_neg normal sign function hnegative, hlower, hnotupper]
  · have hupper : point ∈ upperHalfSpace normal := hpositive
    have hnotlower : point ∉ lowerHalfSpace normal := fun h => (hpositive.trans h).false
    simp [signedExtension_of_nonneg normal sign function hpositive.le, hupper, hnotlower]

theorem integrable_signedExtension (normal : Fin dimension) (sign : ℝ)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : IntegrableOn function (upperHalfSpace normal) volume) :
    Integrable (signedExtension normal sign function) volume := by
  have hreflection := measurePreserving_reflection_lower normal
  have hlower : IntegrableOn (fun point => sign * function (reflection normal point))
      (lowerHalfSpace normal) volume :=
    ((hreflection.integrable_comp_emb
      (reflection normal).toHomeomorph.measurableEmbedding).mpr hfunction).const_mul sign
  exact ((hfunction.integrable_indicator (measurableSet_upperHalfSpace normal)).add
    (hlower.integrable_indicator (measurableSet_lowerHalfSpace normal))).congr
      (signedExtension_ae_eq normal sign function).symm

theorem integrable_mul_test {domain : Set (CoordinateSpace dimension)}
    {function test : CoordinateSpace dimension → ℝ}
    (hfunction : IntegrableOn function domain volume)
    (htest : Continuous test) (hsupport : HasCompactSupport test) :
    IntegrableOn (fun point => function point * test point) domain volume := by
  obtain ⟨bound, hbound⟩ := hsupport.exists_bound_of_continuous htest
  exact hfunction.mul_bdd htest.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

theorem integral_signedExtension_mul (normal : Fin dimension) (sign : ℝ)
    {function test : CoordinateSpace dimension → ℝ}
    (hfunction : IntegrableOn function (upperHalfSpace normal) volume)
    (htest : Continuous test) (hsupport : HasCompactSupport test) :
    ∫ point, signedExtension normal sign function point * test point =
      ∫ point in upperHalfSpace normal,
        function point * (test point + sign * test (reflection normal point)) := by
  have hintegrable : IntegrableOn
      (fun point => signedExtension normal sign function point * test point) Set.univ volume :=
    integrable_mul_test (integrable_signedExtension normal sign hfunction).integrableOn
      htest hsupport
  have htestReflection : Continuous (fun point => sign * test (reflection normal point)) :=
    continuous_const.mul (htest.comp (reflection normal).continuous)
  have hsupportReflection : HasCompactSupport
      (fun point => sign * test (reflection normal point)) :=
    (hsupport.comp_homeomorph (reflection normal).toHomeomorph).mul_left
  have hsplit := integral_split_interface normal
    (hintegrable.mono_set (Set.subset_univ _))
    (hintegrable.mono_set (Set.subset_univ _))
  have hupper :
      (∫ point in upperHalfSpace normal, signedExtension normal sign function point * test point) =
        ∫ point in upperHalfSpace normal, function point * test point :=
    setIntegral_congr_fun (measurableSet_upperHalfSpace normal) fun point hpoint => by
      rw [signedExtension_of_nonneg normal sign function (le_of_lt hpoint)]
  have hlower :
      (∫ point in upperHalfSpace normal,
        signedExtension normal sign function (reflection normal point) *
          test (reflection normal point)) =
        ∫ point in upperHalfSpace normal,
          function point * (sign * test (reflection normal point)) :=
    setIntegral_congr_fun (measurableSet_upperHalfSpace normal) fun point hpoint => by
      rw [signedExtension_reflection normal sign function hpoint]
      ring
  rw [hsplit, integral_lower_reflected, hupper, hlower, ← integral_add
    (integrable_mul_test hfunction htest hsupport)
    (integrable_mul_test hfunction htestReflection hsupportReflection)]
  exact setIntegral_congr_fun (measurableSet_upperHalfSpace normal) fun point _ => by ring

def evenExtension (normal : Fin dimension) (function : CoordinateSpace dimension → ℝ) :=
  signedExtension normal 1 function

def gradientExtension (normal : Fin dimension)
    (gradient : Fin dimension → CoordinateSpace dimension → ℝ) (index : Fin dimension) :=
  signedExtension normal (reflectionSign normal index) (gradient index)

def reflectedMatrix (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (point : CoordinateSpace dimension) (row column : Fin dimension) : ℝ :=
  signedExtension normal (reflectionSign normal row * reflectionSign normal column)
    (fun other => matrix other row column) point

def foldUpper (normal : Fin dimension) (point : CoordinateSpace dimension) :
    CoordinateSpace dimension :=
  if 0 ≤ point normal then point else reflection normal point

theorem foldUpper_apply (normal : Fin dimension) (point : CoordinateSpace dimension)
    (index : Fin dimension) :
    foldUpper normal point index = if index = normal then |point index| else point index := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [foldUpper, ite_eq_left hpoint]
    by_cases hindex : index = normal
    · subst hindex
      simp only [ite_true, abs_of_nonneg hpoint]
    · simp only [ite_eq_right hindex]
  · have hnegative : point normal < 0 := lt_of_not_ge hpoint
    simp only [foldUpper, ite_eq_right hpoint, reflection_apply]
    by_cases hindex : index = normal
    · subst hindex
      simp only [reflectionSign, ite_true, neg_one_mul, abs_of_neg hnegative]
    · simp only [reflectionSign, ite_eq_right hindex, one_mul]

theorem foldUpper_nonneg (normal : Fin dimension) (point : CoordinateSpace dimension) :
    0 ≤ foldUpper normal point normal := by
  rw [foldUpper_apply, ite_eq_left rfl]
  exact abs_nonneg _

theorem norm_foldUpper_sub_le (normal : Fin dimension)
    (first second : CoordinateSpace dimension) :
    ‖foldUpper normal first - foldUpper normal second‖ ≤ ‖first - second‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Real.norm_eq_abs]
  apply Finset.sum_le_sum
  intro index _
  by_cases hindex : index = normal
  · simp only [foldUpper_apply, ite_eq_left hindex]
    apply sq_le_sq.mpr
    simpa only [abs_abs] using abs_abs_sub_abs_le (first index) (second index)
  · simp only [foldUpper_apply, ite_eq_right hindex, le_refl]

theorem evenExtension_lipschitz (normal : Fin dimension)
    (function : CoordinateSpace dimension → ℝ) (constant : ℝ) (hconstant : 0 ≤ constant)
    (hlipschitz : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |function first - function second| ≤ constant * ‖first - second‖)
    (first second : CoordinateSpace dimension) :
    |evenExtension normal function first - evenExtension normal function second| ≤
      constant * ‖first - second‖ := by
  have hfold (point : CoordinateSpace dimension) :
      evenExtension normal function point = function (foldUpper normal point) := by
    by_cases hpoint : 0 ≤ point normal
    · simp only [evenExtension, signedExtension, foldUpper, ite_eq_left hpoint]
    · simp only [evenExtension, signedExtension, foldUpper, ite_eq_right hpoint, one_mul]
  rw [hfold first, hfold second]
  exact (hlipschitz _ (foldUpper_nonneg normal first) _ (foldUpper_nonneg normal second)).trans
    (mul_le_mul_of_nonneg_left (norm_foldUpper_sub_le normal first second) hconstant)

def normalProjection (normal : Fin dimension) (point : CoordinateSpace dimension) :
    CoordinateSpace dimension :=
  point - EuclideanSpace.single normal (point normal)

theorem normalProjection_apply_normal (normal : Fin dimension) (point : CoordinateSpace dimension) :
    normalProjection normal point normal = 0 := by
  simp [normalProjection]

theorem norm_sub_normalProjection (normal : Fin dimension) (point : CoordinateSpace dimension) :
    ‖point - normalProjection normal point‖ = |point normal| := by
  simp [normalProjection, sub_sub_cancel, Real.norm_eq_abs]

theorem abs_function_le_normal_coordinate (normal : Fin dimension)
    (function : CoordinateSpace dimension → ℝ) (constant : ℝ)
    (hlipschitz : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |function first - function second| ≤ constant * ‖first - second‖)
    (hinterface : ∀ point, point normal = 0 → function point = 0)
    {point : CoordinateSpace dimension} (hpoint : 0 ≤ point normal) :
    |function point| ≤ constant * |point normal| := by
  have hprojection := normalProjection_apply_normal normal point
  have h := hlipschitz point hpoint (normalProjection normal point) (by rw [hprojection])
  simpa only [hinterface _ hprojection, sub_zero, norm_sub_normalProjection] using h

theorem oddExtension_lipschitz (normal : Fin dimension)
    (function : CoordinateSpace dimension → ℝ) (constant : ℝ) (hconstant : 0 ≤ constant)
    (hlipschitz : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |function first - function second| ≤ constant * ‖first - second‖)
    (hinterface : ∀ point, point normal = 0 → function point = 0)
    (first second : CoordinateSpace dimension) :
    |signedExtension normal (-1) function first - signedExtension normal (-1) function second| ≤
      constant * ‖first - second‖ := by
  have hcross (upper lower : CoordinateSpace dimension)
      (hupper : 0 ≤ upper normal) (hlower : lower normal < 0) :
      |signedExtension normal (-1) function upper - signedExtension normal (-1) function lower| ≤
        constant * ‖upper - lower‖ := by
    rw [signedExtension_of_nonneg normal (-1) function hupper,
      signedExtension_of_neg normal (-1) function hlower, neg_one_mul, sub_neg_eq_add]
    have hreflection : 0 ≤ (reflection normal lower) normal := by
      rw [reflection_apply_normal]
      linarith
    have hupperBound := abs_function_le_normal_coordinate normal function constant
      hlipschitz hinterface hupper
    have hlowerBound := abs_function_le_normal_coordinate normal function constant
      hlipschitz hinterface hreflection
    have hcoordinate : upper normal - lower normal ≤ ‖upper - lower‖ := by
      have h := PiLp.norm_apply_le (upper - lower) normal
      simpa only [PiLp.sub_apply, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ upper normal - lower normal)] using h
    calc
      |function upper + function (reflection normal lower)| ≤
          |function upper| + |function (reflection normal lower)| := abs_add_le _ _
      _ ≤ constant * |upper normal| + constant * |(reflection normal lower) normal| :=
          add_le_add hupperBound hlowerBound
      _ = constant * (upper normal - lower normal) := by
          rw [reflection_apply_normal, abs_of_nonneg hupper, abs_neg, abs_of_neg hlower]
          ring
      _ ≤ constant * ‖upper - lower‖ := mul_le_mul_of_nonneg_left hcoordinate hconstant
  by_cases hfirst : 0 ≤ first normal
  · by_cases hsecond : 0 ≤ second normal
    · simpa only [signedExtension_of_nonneg normal (-1) function hfirst,
        signedExtension_of_nonneg normal (-1) function hsecond] using
        hlipschitz first hfirst second hsecond
    · exact hcross first second hfirst (lt_of_not_ge hsecond)
  · by_cases hsecond : 0 ≤ second normal
    · have h := hcross second first hsecond (lt_of_not_ge hfirst)
      simpa only [abs_sub_comm, norm_sub_rev] using h
    · have hfirstNegative : first normal < 0 := lt_of_not_ge hfirst
      have hsecondNegative : second normal < 0 := lt_of_not_ge hsecond
      have hfirstReflection : 0 ≤ (reflection normal first) normal := by
        rw [reflection_apply_normal]
        linarith
      have hsecondReflection : 0 ≤ (reflection normal second) normal := by
        rw [reflection_apply_normal]
        linarith
      have hnorm : ‖reflection normal first - reflection normal second‖ = ‖first - second‖ := by
        rw [← map_sub, (reflection normal).norm_map]
      have h := hlipschitz _ hfirstReflection _ hsecondReflection
      simpa only [signedExtension_of_neg normal (-1) function hfirstNegative,
        signedExtension_of_neg normal (-1) function hsecondNegative, neg_one_mul,
        neg_sub_neg, abs_sub_comm, hnorm] using h

theorem reflectedMatrix_mul_gradient (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (gradient : Fin dimension → CoordinateSpace dimension → ℝ)
    (point : CoordinateSpace dimension) (column : Fin dimension) :
    (∑ row, reflectedMatrix normal matrix point row column *
      gradientExtension normal gradient row point) =
      signedExtension normal (reflectionSign normal column)
        (fun other => ∑ row, matrix other row column * gradient row other) point := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [reflectedMatrix, gradientExtension,
      signedExtension_of_nonneg normal _ _ hpoint]
  · have hnegative : point normal < 0 := lt_of_not_ge hpoint
    simp only [reflectedMatrix, gradientExtension,
      signedExtension_of_neg normal _ _ hnegative]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro row _
    calc
      (reflectionSign normal row * reflectionSign normal column *
          matrix (reflection normal point) row column) *
          (reflectionSign normal row * gradient row (reflection normal point)) =
          (reflectionSign normal row * reflectionSign normal row) *
            (reflectionSign normal column *
              (matrix (reflection normal point) row column *
                gradient row (reflection normal point))) := by ring
      _ = _ := by rw [reflectionSign_mul_self, one_mul]

theorem reflectedMatrix_abs_le (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (bound : ℝ)
    (hbound : ∀ point, 0 ≤ point normal →
      ∀ row column, |matrix point row column| ≤ bound)
    (point : CoordinateSpace dimension) (row column : Fin dimension) :
    |reflectedMatrix normal matrix point row column| ≤ bound := by
  by_cases hpoint : 0 ≤ point normal
  · simpa only [reflectedMatrix, signedExtension_of_nonneg normal _ _ hpoint] using
      hbound point hpoint row column
  · have hnegative : point normal < 0 := lt_of_not_ge hpoint
    have hreflected : 0 ≤ (reflection normal point) normal := by
      rw [reflection_apply_normal]
      linarith
    simpa only [reflectedMatrix, signedExtension_of_neg normal _ _ hnegative, abs_mul,
      abs_reflectionSign, one_mul] using hbound (reflection normal point) hreflected row column

theorem reflectedMatrix_elliptic (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (ellipticity : ℝ)
    (helliptic : ∀ point, 0 ≤ point normal → ∀ vector : Fin dimension → ℝ,
      ellipticity * ∑ row, vector row ^ 2 ≤
        ∑ row, ∑ column, matrix point row column * vector row * vector column)
    (point : CoordinateSpace dimension) (vector : Fin dimension → ℝ) :
    ellipticity * ∑ row, vector row ^ 2 ≤
      ∑ row, ∑ column,
        reflectedMatrix normal matrix point row column * vector row * vector column := by
  by_cases hpoint : 0 ≤ point normal
  · simpa only [reflectedMatrix, signedExtension_of_nonneg normal _ _ hpoint] using
      helliptic point hpoint vector
  · have hnegative : point normal < 0 := lt_of_not_ge hpoint
    have hreflected : 0 ≤ (reflection normal point) normal := by
      rw [reflection_apply_normal]
      linarith
    have hsquares :
        (∑ row, (reflectionSign normal row * vector row) ^ 2) = ∑ row, vector row ^ 2 := by
      apply Finset.sum_congr rfl
      intro row _
      rw [mul_pow, pow_two (reflectionSign normal row), reflectionSign_mul_self, one_mul]
    have hquadratic :
        (∑ row, ∑ column, matrix (reflection normal point) row column *
          (reflectionSign normal row * vector row) * (reflectionSign normal column * vector column)) =
        ∑ row, ∑ column,
          reflectedMatrix normal matrix point row column * vector row * vector column := by
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro column _
      simp only [reflectedMatrix, signedExtension_of_neg normal _ _ hnegative]
      ring
    have h := helliptic (reflection normal point) hreflected
      (fun row => reflectionSign normal row * vector row)
    rwa [hsquares, hquadratic] at h

def partialDerivative (index : Fin dimension) (function : CoordinateSpace dimension → ℝ)
    (point : CoordinateSpace dimension) : ℝ :=
  fderiv ℝ function point (EuclideanSpace.single index 1)

theorem partialDerivative_comp_reflection {function : CoordinateSpace dimension → ℝ}
    (hfunction : Differentiable ℝ function) (normal index : Fin dimension)
    (point : CoordinateSpace dimension) :
    partialDerivative index (fun other => function (reflection normal other)) point =
      reflectionSign normal index * partialDerivative index function (reflection normal point) := by
  have hdirection : reflection normal (EuclideanSpace.single index (1 : ℝ)) =
      reflectionSign normal index • EuclideanSpace.single index (1 : ℝ) := by
    ext other
    rw [reflection_apply]
    by_cases hequal : other = index
    · subst hequal
      simp
    · simp [hequal]
  have hderivative := (hfunction (reflection normal point)).hasFDerivAt.comp point
    (reflection normal).toContinuousLinearEquiv.hasFDerivAt
  change fderiv ℝ (function ∘ reflection normal) point (EuclideanSpace.single index 1) = _
  rw [hderivative.fderiv]
  change fderiv ℝ function (reflection normal point)
    (reflection normal (EuclideanSpace.single index 1)) = _
  rw [hdirection, map_smul]
  rfl

def IsTest (domain : Set (CoordinateSpace dimension)) (test : CoordinateSpace dimension → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) test ∧ HasCompactSupport test ∧ tsupport test ⊆ domain

theorem isTest_reflected (normal : Fin dimension)
    {domain : Set (CoordinateSpace dimension)}
    (hreflect : ∀ point, reflection normal point ∈ domain → point ∈ domain)
    {test : CoordinateSpace dimension → ℝ} (htest : IsTest domain test) :
    IsTest domain (fun point => test (reflection normal point)) := by
  refine ⟨htest.1.comp (reflection normal).toContinuousLinearEquiv.contDiff,
    htest.2.1.comp_homeomorph (reflection normal).toHomeomorph, ?_⟩
  intro point hpoint
  have hsupport : reflection normal point ∈ tsupport test :=
    (Set.ext_iff.mp
      (tsupport_comp_eq_preimage test (reflection normal).toHomeomorph) point).mp hpoint
  exact hreflect point (htest.2.2 hsupport)

theorem isTest_add {domain : Set (CoordinateSpace dimension)}
    {first second : CoordinateSpace dimension → ℝ}
    (hfirst : IsTest domain first) (hsecond : IsTest domain second) :
    IsTest domain (first + second) := by
  refine ⟨hfirst.1.add hsecond.1, hfirst.2.1.add hsecond.2.1, ?_⟩
  exact (tsupport_add first second).trans (Set.union_subset hfirst.2.2 hsecond.2.2)

theorem neumann_flux_weakForm_reflection (normal : Fin dimension)
    {domain : Set (CoordinateSpace dimension)}
    (hreflect : ∀ point, reflection normal point ∈ domain → point ∈ domain)
    (flux : Fin dimension → CoordinateSpace dimension → ℝ)
    (forcing : CoordinateSpace dimension → ℝ)
    (hflux : ∀ column, IntegrableOn (flux column) (upperHalfSpace normal) volume)
    (hforcing : IntegrableOn forcing (upperHalfSpace normal) volume)
    (hneumann : ∀ test : CoordinateSpace dimension → ℝ, IsTest domain test →
      (∑ column, ∫ point in upperHalfSpace normal,
        flux column point * partialDerivative column test point) =
        ∫ point in upperHalfSpace normal, forcing point * test point)
    (test : CoordinateSpace dimension → ℝ) (htest : IsTest domain test) :
    (∑ column, ∫ point,
      signedExtension normal (reflectionSign normal column) (flux column) point *
        partialDerivative column test point) =
      ∫ point, evenExtension normal forcing point * test point := by
  let reflectedTest : CoordinateSpace dimension → ℝ := fun point => test (reflection normal point)
  let symmetrized : CoordinateSpace dimension → ℝ := test + reflectedTest
  have hreflection : IsTest domain reflectedTest := isTest_reflected normal hreflect htest
  have hsymmetrized : IsTest domain symmetrized := isTest_add htest hreflection
  have hdifferentiable : Differentiable ℝ test := htest.1.differentiable (by simp)
  have hreflectionDifferentiable : Differentiable ℝ reflectedTest :=
    hreflection.1.differentiable (by simp)
  have hderivative (column : Fin dimension) (point : CoordinateSpace dimension) :
      partialDerivative column symmetrized point = partialDerivative column test point +
        reflectionSign normal column * partialDerivative column test (reflection normal point) := by
    change fderiv ℝ (test + reflectedTest) point (EuclideanSpace.single column 1) = _
    rw [fderiv_add (hdifferentiable point) (hreflectionDifferentiable point)]
    change partialDerivative column test point + partialDerivative column reflectedTest point = _
    rw [partialDerivative_comp_reflection hdifferentiable normal column point]
  have hpartialContinuous (column : Fin dimension) : Continuous (partialDerivative column test) :=
    (htest.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpartialCompact (column : Fin dimension) : HasCompactSupport (partialDerivative column test) :=
    htest.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single column 1)
  calc
    (∑ column, ∫ point,
      signedExtension normal (reflectionSign normal column) (flux column) point *
        partialDerivative column test point) =
        ∑ column, ∫ point in upperHalfSpace normal,
          flux column point * partialDerivative column symmetrized point := by
      apply Finset.sum_congr rfl
      intro column _
      rw [integral_signedExtension_mul normal (reflectionSign normal column)
        (hflux column) (hpartialContinuous column) (hpartialCompact column)]
      exact setIntegral_congr_fun (measurableSet_upperHalfSpace normal)
        (fun point _ => by rw [hderivative])
    _ = ∫ point in upperHalfSpace normal, forcing point * symmetrized point :=
      hneumann symmetrized hsymmetrized
    _ = ∫ point, evenExtension normal forcing point * test point := by
      rw [evenExtension, integral_signedExtension_mul normal 1 hforcing
        htest.1.continuous htest.2.1]
      simp only [symmetrized, reflectedTest, Pi.add_apply, one_mul]

theorem neumann_matrix_weakForm_reflection_on_ball (normal : Fin dimension) (radius : ℝ)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (gradient : Fin dimension → CoordinateSpace dimension → ℝ)
    (forcing : CoordinateSpace dimension → ℝ)
    (hflux : ∀ column, IntegrableOn
      (fun point => ∑ row, matrix point row column * gradient row point)
      (upperHalfSpace normal) volume)
    (hforcing : IntegrableOn forcing (upperHalfSpace normal) volume)
    (hneumann : ∀ test : CoordinateSpace dimension → ℝ,
      IsTest (Metric.ball 0 radius) test →
      (∑ column, ∫ point in upperHalfSpace normal,
        (∑ row, matrix point row column * gradient row point) * partialDerivative column test point) =
        ∫ point in upperHalfSpace normal, forcing point * test point)
    (test : CoordinateSpace dimension → ℝ)
    (htest : IsTest (Metric.ball 0 radius) test) :
    (∑ column, ∫ point,
      (∑ row, reflectedMatrix normal matrix point row column *
        gradientExtension normal gradient row point) * partialDerivative column test point) =
      ∫ point, evenExtension normal forcing point * test point := by
  simp_rw [reflectedMatrix_mul_gradient]
  apply neumann_flux_weakForm_reflection normal
    (fun point hpoint => by
      simpa only [Metric.mem_ball, dist_zero_right, (reflection normal).norm_map] using hpoint)
    (fun column point => ∑ row, matrix point row column * gradient row point)
    forcing hflux hforcing hneumann test htest

end JSPPenrose.NeumannReflection
