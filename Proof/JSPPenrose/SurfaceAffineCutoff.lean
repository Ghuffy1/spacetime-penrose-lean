module

public import JSPPenrose.AffineRegularPerturbation
public import JSPPenrose.CompactRegularLevelPersistence
public import JSPPenrose.SurfaceCoordinateFrame
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
A local affine perturbation becomes a globally smooth surface function
by a genuine chart cutoff. Its zero level is regular on the selected
core, and all finitely many coordinate derivatives have uniform linear
bounds in the three perturbation parameters on compact chart windows.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceAffineCutoff

noncomputable section

open Filter Function Manifold Set
open scoped BigOperators Classical ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def coordinateAffine (center : S) (cutoff : S → ℝ) (parameter : SpatialPoint) : S → ℝ :=
  fun point => cutoff point *
    AffineRegularPerturbation.affine parameter ((extChartAt (𝓡 2) center) point)

theorem coordinateAffine_smooth (center : S) {cutoff : S → ℝ}
    (hcutoff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : tsupport cutoff ⊆ (extChartAt (𝓡 2) center).source)
    (parameter : SpatialPoint) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (coordinateAffine center cutoff parameter) := by
  have hsupportProduct : tsupport (coordinateAffine center cutoff parameter) ⊆ tsupport cutoff :=
    tsupport_mul_subset_left
  apply contMDiff_of_tsupport
  intro point hpoint
  have hsource := hsupport (hsupportProduct hpoint)
  exact (hcutoff point).mul
    ((AffineRegularPerturbation.affine_contDiff parameter).comp_contMDiffAt
      (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hsource)))

def affineDirections (center : S) (cutoff : S → ℝ) : Fin 3 → S → ℝ :=
  fun index => Fin.cases cutoff
    (fun coordinate point => cutoff point * (extChartAt (𝓡 2) center point) coordinate) index

theorem coordinateAffine_eq_sum (center : S) (cutoff : S → ℝ) (parameter : SpatialPoint) :
    coordinateAffine center cutoff parameter =
      fun point => ∑ index : Fin 3, parameter index * affineDirections center cutoff index point := by
  funext point
  simp only [coordinateAffine, affineDirections, AffineRegularPerturbation.affine,
    Fin.sum_univ_three, Fin.cases_zero]
  change cutoff point *
    (parameter 0 + parameter 1 * (extChartAt (𝓡 2) center point) 0 +
      parameter 2 * (extChartAt (𝓡 2) center point) 1) =
    parameter 0 * cutoff point +
      parameter 1 * (cutoff point * (extChartAt (𝓡 2) center point) 0) +
      parameter 2 * (cutoff point * (extChartAt (𝓡 2) center point) 1)
  ring

theorem affineDirections_smooth (center : S) {cutoff : S → ℝ}
    (hcutoff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : tsupport cutoff ⊆ (extChartAt (𝓡 2) center).source) (index : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (affineDirections center cutoff index) := by
  have hidentity : affineDirections center cutoff index =
      coordinateAffine center cutoff (EuclideanSpace.single index 1) := by
    rw [coordinateAffine_eq_sum]
    funext point
    simp [PiLp.single_apply]
  rw [hidentity]
  exact coordinateAffine_smooth center hcutoff hsupport _

theorem perturbation_eq_linearPerturbation (center : S) (cutoff function : S → ℝ)
    (parameter : SpatialPoint) :
    (fun point => function point + coordinateAffine center cutoff parameter point) =
      EmbeddedSurface.linearPerturbation function (affineDirections center cutoff)
        (WithLp.ofLp parameter) := by
  rw [coordinateAffine_eq_sum]
  rfl

theorem exists_small_core_regular_perturbation (center : S)
    {cutoff function : S → ℝ} (hcutoff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (hsupport : tsupport cutoff ⊆ (extChartAt (𝓡 2) center).source)
    {core : Set S} (hcoreSource : core ⊆ (extChartAt (𝓡 2) center).source)
    (hone : ∀ point ∈ core, cutoff =ᶠ[𝓝 point] (fun _ => (1 : ℝ)))
    {size : ℝ} (hsize : 0 < size) :
    ∃ parameter : SpatialPoint, ‖parameter‖ < size ∧
      ∀ point ∈ core, function point + coordinateAffine center cutoff parameter point = 0 →
        mvfderiv (I := 𝓡 2)
          (fun other => function other + coordinateAffine center cutoff parameter other) point ≠ 0 := by
  let chart := extChartAt (𝓡 2) center
  let coordinateFunction := function ∘ chart.symm
  have hcoordinateSmooth : ContDiffOn ℝ 2 coordinateFunction chart.target :=
    ((hfunction.comp_contMDiffOn (contMDiffOn_extChartAt_symm center)).contDiffOn).of_le (by simp)
  obtain ⟨parameter, hparameter, hregular⟩ :=
    AffineRegularPerturbation.exists_small_regular_parameter (isOpen_extChartAt_target center)
      hcoordinateSmooth hsize
  refine ⟨parameter, hparameter, ?_⟩
  intro point hpoint hzero hsingular
  have hsource := hcoreSource hpoint
  have htarget := chart.map_source hsource
  have hgerm : (fun coordinate =>
      function (chart.symm coordinate) + coordinateAffine center cutoff parameter (chart.symm coordinate))
      =ᶠ[𝓝 (chart point)] AffineRegularPerturbation.perturb coordinateFunction parameter := by
    have hcutoffNear := (continuousAt_extChartAt_symm'' (I := 𝓡 2) (x := center) htarget).tendsto.eventually
      (show ∀ᶠ other in 𝓝 (chart.symm (chart point)), cutoff other = 1 by
        rw [chart.left_inv hsource]
        exact hone point hpoint)
    filter_upwards [hcutoffNear, (isOpen_extChartAt_target center).mem_nhds htarget]
      with coordinate hcutoffValue hcoordinate
    change cutoff (chart.symm coordinate) = 1 at hcutoffValue
    change function (chart.symm coordinate) + cutoff (chart.symm coordinate) *
      AffineRegularPerturbation.affine parameter (chart (chart.symm coordinate)) =
      function (chart.symm coordinate) + AffineRegularPerturbation.affine parameter coordinate
    rw [hcutoffValue, one_mul, chart.right_inv hcoordinate]
  have hzeroCoordinate : AffineRegularPerturbation.perturb coordinateFunction parameter (chart point) = 0 := by
    have hequal := hgerm.eq_of_nhds
    rw [chart.left_inv hsource] at hequal
    exact hequal.symm.trans hzero
  apply hregular (chart point) htarget hzeroCoordinate
  have hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => function other + coordinateAffine center cutoff parameter other) :=
    hfunction.add (coordinateAffine_smooth center hcutoff hsupport parameter)
  have hinverse : MDifferentiableAt (𝓡 2) (𝓡 2) chart.symm (chart point) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) center (chart point) htarget).contMDiffAt
      ((isOpen_extChartAt_target center).mem_nhds htarget)).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp (chart point)
    (hsmooth.mdifferentiable (by simp) (chart.symm (chart point))) hinverse
  rw [chart.left_inv hsource, hsingular, ContinuousLinearMap.zero_comp] at hchain
  have hzeroPullback : fderiv ℝ
      ((fun other => function other + coordinateAffine center cutoff parameter other) ∘ chart.symm)
      (chart point) = 0 := by
    apply ContinuousLinearMap.ext
    intro vector
    have hevaluated := congrArg
      (fun derivative : TangentSpace (𝓡 2) (chart point) →L[ℝ] ℝ =>
        derivative ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (chart point)).symm vector)) hchain
    simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, zero_apply] at hevaluated
    change fderiv ℝ
      ((fun other => function other + coordinateAffine center cutoff parameter other) ∘ chart.symm)
      (chart point) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (chart point))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (chart point)).symm vector)) = 0 at hevaluated
    simpa only [ContinuousLinearEquiv.apply_symm_apply, zero_apply] using hevaluated
  have hequal : fderiv ℝ
      (fun coordinate => function (chart.symm coordinate) +
        coordinateAffine center cutoff parameter (chart.symm coordinate)) (chart point) =
      fderiv ℝ (AffineRegularPerturbation.perturb coordinateFunction parameter) (chart point) :=
    hgerm.fderiv_eq
  exact hequal.symm.trans hzeroPullback

theorem exists_uniform_coordinate_derivative_bound (center : S) {cutoff : S → ℝ}
    (hcutoff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : tsupport cutoff ⊆ (extChartAt (𝓡 2) center).source)
    (otherCenter : S) {compact : Set SurfacePoint} (hcompact : IsCompact compact)
    (htarget : compact ⊆ (extChartAt (𝓡 2) otherCenter).target) (order : ℕ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ parameter : SpatialPoint, ∀ point ∈ compact,
      ‖iteratedFDeriv ℝ order
        ((coordinateAffine center cutoff parameter) ∘ (extChartAt (𝓡 2) otherCenter).symm) point‖ ≤
          bound * ‖parameter‖ := by
  classical
  let coordinateDirection := fun index : Fin 3 =>
    affineDirections center cutoff index ∘ (extChartAt (𝓡 2) otherCenter).symm
  have hsmooth : ∀ index : Fin 3, ContDiffOn ℝ ∞ (coordinateDirection index)
      (extChartAt (𝓡 2) otherCenter).target :=
    fun index => ((affineDirections_smooth center hcutoff hsupport index).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm otherCenter)).contDiffOn
  have hcontinuous (index : Fin 3) :
      ContinuousOn (fun point => ‖iteratedFDeriv ℝ order (coordinateDirection index) point‖) compact := by
    intro point hpoint
    have hregularity : ContDiffAt ℝ ∞ (coordinateDirection index) point :=
      (hsmooth index point (htarget hpoint)).contDiffAt
        ((isOpen_extChartAt_target otherCenter).mem_nhds (htarget hpoint))
    exact (hregularity.continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  choose bound hbound using fun index : Fin 3 => hcompact.bddAbove_image (hcontinuous index)
  let total := 1 + ∑ index : Fin 3, max (bound index) 0
  have htotal : 0 < total := by
    have : 0 ≤ ∑ index : Fin 3, max (bound index) 0 :=
      Finset.sum_nonneg (fun _ _ => le_max_right _ _)
    dsimp only [total]
    linarith
  refine ⟨total, htotal, ?_⟩
  intro parameter point hpoint
  have hparameter (index : Fin 3) : |parameter index| ≤ ‖parameter‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le parameter index
  have hboundAt (index : Fin 3) :
      ‖iteratedFDeriv ℝ order (coordinateDirection index) point‖ ≤ max (bound index) 0 :=
    (hbound index ⟨point, hpoint, rfl⟩).trans (le_max_left _ _)
  have hequal : ((coordinateAffine center cutoff parameter) ∘
      (extChartAt (𝓡 2) otherCenter).symm) =
      fun coordinate => ∑ index : Fin 3, parameter index • coordinateDirection index coordinate := by
    rw [coordinateAffine_eq_sum]
    rfl
  rw [hequal, iteratedFDeriv_fun_sum_apply (fun index _ =>
    (((hsmooth index point (htarget hpoint)).contDiffAt
      ((isOpen_extChartAt_target otherCenter).mem_nhds (htarget hpoint))).of_le (by simp)).const_smul _)]
  calc
    _ ≤ ∑ index : Fin 3,
        ‖iteratedFDeriv ℝ order (fun coordinate => parameter index • coordinateDirection index coordinate) point‖ :=
      norm_sum_le _ _
    _ = ∑ index : Fin 3, |parameter index| *
        ‖iteratedFDeriv ℝ order (coordinateDirection index) point‖ := by
      apply Finset.sum_congr rfl
      intro index _
      rw [iteratedFDeriv_const_smul_apply' (((hsmooth index point (htarget hpoint)).contDiffAt
        ((isOpen_extChartAt_target otherCenter).mem_nhds (htarget hpoint))).of_le (by simp)),
        norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ index : Fin 3, ‖parameter‖ * max (bound index) 0 := by
      apply Finset.sum_le_sum
      intro index _
      exact mul_le_mul (hparameter index) (hboundAt index) (norm_nonneg _) (norm_nonneg _)
    _ = ‖parameter‖ * ∑ index : Fin 3, max (bound index) 0 := (Finset.mul_sum _ _ _).symm
    _ ≤ total * ‖parameter‖ := by
      dsimp only [total]
      nlinarith only [norm_nonneg parameter]

end

end JSPPenrose.SurfaceAffineCutoff
