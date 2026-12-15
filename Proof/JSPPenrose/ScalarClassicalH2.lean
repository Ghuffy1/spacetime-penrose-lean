module

public import JSPPenrose.ScalarInteriorH2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
The weak second derivatives produced by the interior H2 estimate agree with
the classical coordinate second partials of a locally C2 scalar. The sphere
has zero volume, so identification on the open ball determines the L2 class
on the closed ball. The quantitative constant is inherited from the H2 bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem euclidean_ball_ae_eq_closedBall (center : SpatialPoint) (radius : ℝ) :
    ball center radius =ᵐ[volume] closedBall center radius := by
  apply ae_eq_set.mpr
  constructor
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  · rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume center radius

/-- A weak derivative on a closed ball is the classical derivative almost
everywhere when the represented function is C1 on the open ball. -/
theorem weakDerivOn_closedBall_eq_classical_ae
    (center : SpatialPoint) (radius : ℝ) (index : SpatialIndex)
    (function : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 1 function (ball center radius))
    (first second : Lp ℝ 2 (volume.restrict (closedBall center radius)))
    (hfirst : (first : SpatialPoint → ℝ) =ᵐ[volume.restrict (closedBall center radius)] function)
    (hweak : HasWeakDerivOn (closedBall center radius) index first second) :
    (second : SpatialPoint → ℝ) =ᵐ[volume.restrict (closedBall center radius)]
      partialD index function := by
  let : IsFiniteMeasure (volume.restrict (closedBall center radius)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_closedBall center radius).measure_lt_top⟩
  have hsecondIntegrable : IntegrableOn (second : SpatialPoint → ℝ)
      (closedBall center radius) volume :=
    MemLp.integrable one_le_two (Lp.memLp second)
  have hsecondLocal : LocallyIntegrableOn (second : SpatialPoint → ℝ)
      (ball center radius) volume :=
    hsecondIntegrable.locallyIntegrableOn.mono_set ball_subset_closedBall
  have hpartialContinuous : ContinuousOn (partialD index function) (ball center radius) :=
    (hfunction.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hpartialLocal : LocallyIntegrableOn (partialD index function)
      (ball center radius) volume :=
    hpartialContinuous.locallyIntegrableOn isOpen_ball.measurableSet
  have hweakOpen : HasWeakDerivAlong volume (EuclideanSpace.single index 1)
      (ball center radius) function (second : SpatialPoint → ℝ) := by
    intro test htest hsupport hsubset
    change (∫ point in ball center radius, function point * partialD index test point) =
      -∫ point in ball center radius, (second point : ℝ) * test point
    have hidentity := hweak test htest hsupport (hsubset.trans ball_subset_closedBall)
    have hfirstIntegral :
        (∫ point in closedBall center radius, (first point : ℝ) * partialD index test point) =
          ∫ point in closedBall center radius, function point * partialD index test point := by
      apply integral_congr_ae
      filter_upwards [hfirst] with point hpoint
      rw [hpoint]
    have htestZero (point : SpatialPoint) (hpoint : point ∉ ball center radius) :
        test point = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset h))
    have hpartialZero (point : SpatialPoint) (hpoint : point ∉ ball center radius) :
        partialD index test point = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hpoint (hsubset (tsupport_partialD_subset index test h)))
    have hleft :
        (∫ point in closedBall center radius, function point * partialD index test point) =
          ∫ point in ball center radius, function point * partialD index test point :=
      setIntegral_shrink_of_forall_eq_zero ball_subset_closedBall
        (fun point hpoint => by rw [hpartialZero point hpoint, mul_zero])
    have hright :
        (∫ point in closedBall center radius, (second point : ℝ) * test point) =
          ∫ point in ball center radius, (second point : ℝ) * test point :=
      setIntegral_shrink_of_forall_eq_zero ball_subset_closedBall
        (fun point hpoint => by rw [htestZero point hpoint, mul_zero])
    rw [hfirstIntegral, hleft, hright] at hidentity
    exact hidentity
  have hclassicalOpen : HasWeakDerivAlong volume (EuclideanSpace.single index 1)
      (ball center radius) function (partialD index function) := by
    intro test htest hsupport hsubset
    exact setIntegral_mul_partialD_eq_neg isOpen_ball hfunction htest hsupport hsubset index
  have hidentity := HasWeakDerivAlong.ae_eq isOpen_ball hsecondLocal hpartialLocal
    hweakOpen hclassicalOpen
  have hmeasure : volume.restrict (ball center radius) =
      volume.restrict (closedBall center radius) :=
    Measure.restrict_congr_set (euclidean_ball_ae_eq_closedBall center radius)
  rw [hmeasure] at hidentity
  exact hidentity

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The interior H2 estimate bounds the actual classical coordinate second
partials in L2 on a closed ball. All constants precede the scalar, its scale,
and its value bound. Only local C2 regularity on the cutoff support is used. -/
theorem exists_uniform_classical_secondPartials_L2_on_closedBall
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff) (hnonempty : (tsupport cutoff).Nonempty)
    (htarget : tsupport cutoff ⊆ coordinateChart.chart.target)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hregionCutoff : ∀ point ∈ region, cutoff point = 1)
    (center : SpatialPoint) (radius : ℝ) (_hpositive : 0 < radius)
    (hballRegion : closedBall center radius ⊆ region) :
    ∃ constant ≥ (0 : ℝ), ∀ function : M → ℝ, ∀ scale bound : ℝ,
      0 ≤ bound → |scale| ≤ 1 →
      (∀ point ∈ tsupport cutoff,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff,
        -data.laplacian function (coordinateChart.chart.symm point) =
          data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
            (fun other => scale * forcing other) (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff, |function (coordinateChart.chart.symm point)| ≤ bound) →
      (∀ k i : SpatialIndex,
        ∃ hsecond : MemLp (partialD k (partialD i (function ∘ coordinateChart.chart.symm)))
            2 (volume.restrict (closedBall center radius)),
          ‖hsecond.toLp (partialD k (partialD i (function ∘ coordinateChart.chart.symm)))‖ ≤
              constant * (1 + bound) ∧
            IntegrableOn
              (fun point => (partialD k (partialD i (function ∘ coordinateChart.chart.symm)) point) ^ 2)
              (closedBall center radius) volume ∧
            (∫ point in closedBall center radius,
                (partialD k (partialD i (function ∘ coordinateChart.chart.symm)) point) ^ 2) ≤
              constant ^ 2 * (1 + bound) ^ 2) ∧
        IntegrableOn (fun point => ∑ k : SpatialIndex, ∑ i : SpatialIndex,
          (partialD k (partialD i (function ∘ coordinateChart.chart.symm)) point) ^ 2)
          (closedBall center radius) volume ∧
        (∫ point in closedBall center radius, ∑ k : SpatialIndex, ∑ i : SpatialIndex,
          (partialD k (partialD i (function ∘ coordinateChart.chart.symm)) point) ^ 2) ≤
          9 * constant ^ 2 * (1 + bound) ^ 2 := by
  obtain ⟨constant, hconstant, hestimate⟩ :=
    coordinateChart.exists_uniform_interior_H2_on_cutoff_one data drift regularizer forcing
      hdrift hregularizer hforcing cutoff hcutoff hsupport hnonempty htarget
      region (closedBall center radius) hregion hregionCutoff
      (isCompact_closedBall center radius) hballRegion
  refine ⟨constant, hconstant, ?_⟩
  intro function scale bound hbound hscale hfunction hequation hvalue
  obtain ⟨hgradient, hsecondEstimate⟩ :=
    hestimate function scale bound hbound hscale hfunction hequation hvalue
  let coordinate := function ∘ coordinateChart.chart.symm
  have hregionSupport : region ⊆ tsupport cutoff := by
    intro point hpoint
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [hregionCutoff point hpoint]
    exact one_ne_zero
  have hcoordinate : ContDiffOn ℝ 2 coordinate region := fun point hpoint =>
    (coordinateChart.scalar_contDiffAt_of_contMDiffAt_two function
      (htarget (hregionSupport hpoint)) (hfunction point (hregionSupport hpoint))).contDiffWithinAt
  have hcoordinateBall : ContDiffOn ℝ 2 coordinate (ball center radius) :=
    hcoordinate.mono (ball_subset_closedBall.trans hballRegion)
  have hentries (k i : SpatialIndex) :
      ∃ hsecond : MemLp (partialD k (partialD i coordinate))
          2 (volume.restrict (closedBall center radius)),
        ‖hsecond.toLp (partialD k (partialD i coordinate))‖ ≤ constant * (1 + bound) ∧
          IntegrableOn (fun point => (partialD k (partialD i coordinate) point) ^ 2)
            (closedBall center radius) volume ∧
          (∫ point in closedBall center radius, (partialD k (partialD i coordinate) point) ^ 2) ≤
            constant ^ 2 * (1 + bound) ^ 2 := by
    obtain ⟨second, hweak, hsecondBound⟩ := hsecondEstimate k i
    let first : Lp ℝ 2 (volume.restrict (closedBall center radius)) :=
      restrictL2 (Ω := closedBall center radius) (extendL2 hregion.measurableSet
        ((hgradient i).toLp (partialD i coordinate)))
    have hfirst : (first : SpatialPoint → ℝ) =ᵐ[volume.restrict (closedBall center radius)]
        partialD i coordinate :=
      (coeFn_restrictL2_extendL2_of_subset hregion.measurableSet
        (isClosed_closedBall.measurableSet) hballRegion
        ((hgradient i).toLp (partialD i coordinate))).trans
        (ae_restrict_of_ae_restrict_of_subset hballRegion (hgradient i).coeFn_toLp)
    have hfirstSmooth : ContDiffOn ℝ 1 (partialD i coordinate) (ball center radius) :=
      (hcoordinateBall.fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply contDiffOn_const
    have hclassical := weakDerivOn_closedBall_eq_classical_ae center radius k
      (partialD i coordinate) hfirstSmooth first second hfirst hweak
    have hsecond : MemLp (partialD k (partialD i coordinate))
        2 (volume.restrict (closedBall center radius)) :=
      (Lp.memLp second).ae_eq hclassical
    have hclass : hsecond.toLp (partialD k (partialD i coordinate)) = second := by
      apply Lp.ext
      exact hsecond.coeFn_toLp.trans hclassical.symm
    have hnorm : ‖hsecond.toLp (partialD k (partialD i coordinate))‖ ≤
        constant * (1 + bound) := by
      rw [hclass]
      exact hsecondBound
    refine ⟨hsecond, hnorm, hsecond.integrable_sq, ?_⟩
    rw [← lp_norm_sq_eq_integral_sq hsecond]
    calc
      _ ≤ (constant * (1 + bound)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hconstant (by linarith))).mpr hnorm
      _ = constant ^ 2 * (1 + bound) ^ 2 := mul_pow _ _ _
  have hintegrable (k i : SpatialIndex) :
      IntegrableOn (fun point => (partialD k (partialD i coordinate) point) ^ 2)
        (closedBall center radius) volume :=
    (hentries k i).choose_spec.2.1
  refine ⟨hentries, integrable_finsetSum _ (fun k _ =>
    integrable_finsetSum _ (fun i _ => hintegrable k i)), ?_⟩
  calc
    _ = ∑ k : SpatialIndex, ∑ i : SpatialIndex,
        ∫ point in closedBall center radius, (partialD k (partialD i coordinate) point) ^ 2 := by
      rw [integral_finsetSum _ (fun k _ =>
        integrable_finsetSum _ (fun i _ => hintegrable k i))]
      apply Finset.sum_congr rfl
      intro k _
      exact integral_finsetSum _ (fun i _ => hintegrable k i)
    _ ≤ ∑ _k : SpatialIndex, ∑ _i : SpatialIndex, constant ^ 2 * (1 + bound) ^ 2 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => (hentries k i).choose_spec.2.2
    _ = 9 * constant ^ 2 * (1 + bound) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring

end SmoothCoordinateChart

end

end JSPPenrose
