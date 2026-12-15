module

public import JSPPenrose.UniformTranslatedGradientHolder
public import JSPPenrose.UniformPrincipalSourceHolder
public import JSPPenrose.InteriorDifferenceGraph
public import Mathlib.Analysis.Calculus.MeanValue

/-! A bounded classical gradient controls the L6 norm and the actual weak difference quotients. -/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section
open scoped ENNReal

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem gradient_six_norm_bound_of_ae_bound
    (region : Set SpatialPoint) [IsFiniteMeasure (volume.restrict region)]
    (field : SpatialPoint → SpatialPoint)
    (hmeasurable : AEStronglyMeasurable field (volume.restrict region))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hfield : ∀ᵐ point ∂volume.restrict region, ‖field point‖ ≤ bound) :
    MemLp field 6 (volume.restrict region) ∧
      (eLpNorm field 6 (volume.restrict region)).toReal ≤
        (measureUnivNNReal (volume.restrict region) : ℝ) ^ (1 / 6 : ℝ) * bound := by
  have hmem : MemLp field 6 (volume.restrict region) := MemLp.of_bound hmeasurable bound hfield
  let value := hmem.toLp field
  have hnorm : ‖value‖ ≤
      (measureUnivNNReal (volume.restrict region) : ℝ) ^ ((6 : ℝ≥0∞).toReal⁻¹) * bound := by
    apply Lp.norm_le_of_ae_bound hbound
    filter_upwards [hmem.coeFn_toLp, hfield] with point hequal hpoint
    rwa [hequal]
  refine ⟨hmem, ?_⟩
  rw [← Lp.norm_toLp field hmem]
  simpa only [ENNReal.toReal_ofNat, one_div] using hnorm

theorem interior_difference_bound_of_C1_representative
    (domain region : Set SpatialPoint) (hdomain : IsOpen domain) (hregion : MeasurableSet region)
    (hsubset : region ⊆ domain) (hconvex : Convex ℝ domain)
    (graph : H1amb domain) (representative : SpatialPoint → ℝ)
    (hregular : ContDiffOn ℝ 1 representative domain)
    (hvalue : representative =ᵐ[volume.restrict domain] graph 0)
    (bound : ℝ) (_hbound : 0 ≤ bound)
    (hgradient : ∀ point ∈ domain, ‖gradient representative point‖ ≤ bound)
    (direction : Fin 3) (step : ℝ) (hstep : step ≠ 0)
    (hshiftInside : ∀ point ∈ region, point + hshift direction step ∈ domain) :
    ∀ᵐ point ∂volume.restrict region,
      |interiorDifferenceGraph hdomain.measurableSet hregion direction step graph 0 point| ≤ bound := by
  have hpointwise (point : SpatialPoint) (hpoint : point ∈ region) :
      |(representative (point + hshift direction step) - representative point) / step| ≤ bound := by
    have hdifferentiable (point : SpatialPoint) (hp : point ∈ domain) :
        DifferentiableAt ℝ representative point :=
      (hregular.contDiffAt (hdomain.mem_nhds hp)).differentiableAt (by norm_num)
    have hderivative (point : SpatialPoint) (hp : point ∈ domain) :
        ‖fderiv ℝ representative point‖ ≤ bound := by
      rw [CompactFlatHessian.norm_fderiv_eq_norm_gradient]
      exact hgradient point hp
    have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le hdifferentiable hderivative
      hconvex (hsubset hpoint) (hshiftInside point hpoint)
    have hshiftNorm : ‖hshift direction step‖ = |step| := by
      simp only [hshift, norm_smul, Real.norm_eq_abs, EuclideanSpace.single,
        PiLp.norm_single, norm_one, mul_one]
    have hnumerator : |representative (point + hshift direction step) - representative point| ≤
        bound * |step| := by
      simpa only [Real.norm_eq_abs, add_sub_cancel_left, hshiftNorm] using hmean
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hstep)).mpr hnumerator
  have hvalueGlobal : ∀ᵐ point ∂volume, point ∈ domain → representative point = graph 0 point :=
    (ae_restrict_iff' hdomain.measurableSet).mp hvalue
  filter_upwards [interiorDifferenceComponent_ae hdomain.measurableSet hregion hsubset
      direction step hshiftInside (graph 0), ae_restrict_of_ae hvalueGlobal,
    ae_restrict_of_ae (ae_comp_add_right (hshift direction step) hvalueGlobal), ae_restrict_mem hregion]
    with point hformula hvaluePoint hvalueShift hpoint
  change |interiorDifferenceComponent hdomain.measurableSet hregion direction step (graph 0) point| ≤ bound
  rw [hformula, ← hvaluePoint (hsubset hpoint), ← hvalueShift (hshiftInside point hpoint)]
  exact hpointwise point hpoint

end

end JSPPenrose.NonlinearEvans
