module

public import PoissonPorts.GeometricMeanReconstruction
public import JSPPenrose.NonlinearEvansEnergy
public import JSPPenrose.ScalarH4C2
public import EllipticPdes.Extension.Basic

/-!
Geometric L2 mean-excess decay of an actual W12 gradient upgrades its
continuous scalar representative to C1. Applied to the first partials
of a C1 scalar, the same argument gives C2 on a smaller ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.Campanato

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical ContDiff RealInnerProductSpace Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NonlinearEvans

theorem contDiffOn_one_of_graph_geometric_excess
    (center : SpatialPoint) (radius scale rate bound exponent : ℝ)
    (hradius : 0 < radius) (hscale : 0 < scale) (hscaleSmall : scale < 1)
    (hrate : 0 < rate) (hrateSmall : rate < 1) (hbound : 0 ≤ bound)
    (hexponent : 0 < exponent) (hscaleExponent : scale ^ exponent = rate)
    (function : SpatialPoint → ℝ)
    (hfunction : ContinuousOn function (ball center (2 * radius)))
    (graph : H1amb (ball center (2 * radius)))
    (hgraph : graph ∈ W12 (ball center (2 * radius)))
    (hvalue : (graph 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center (2 * radius))] function)
    (hexcess : ∀ point ∈ ball center radius, ∀ index : ℕ,
      rmsDeviation (volume.restrict (ball point (radius * scale ^ index)))
        (vectorOfClasses (fun column => graph column.succ)) ≤ bound * rate ^ index) :
    ContDiffOn ℝ 1 function (ball center ((1 - scale) * radius / 2)) := by
  let innerRadius := (1 - scale) * radius / 2
  let region := ball center innerRadius
  have hinnerLe : innerRadius ≤ radius := by
    dsimp only [innerRadius]
    nlinarith only [hradius, mul_pos hscale hradius]
  have hregionMiddle : region ⊆ ball center radius := ball_subset_ball hinnerLe
  have hregionOuter : region ⊆ ball center (2 * radius) :=
    hregionMiddle.trans (ball_subset_ball (by linarith : radius ≤ 2 * radius))
  letI : IsFiniteMeasure (volume.restrict region) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨field, _, _, hequal, _, hcontinuous⟩ :=
    exists_holder_representative_of_geometric_mean_excess center radius scale rate bound exponent
      hradius hscale hscaleSmall hrate hrateSmall hbound hexponent hscaleExponent
      (vectorOfClasses (fun column => graph column.succ)) (Lp.memLp _) hexcess
  have hfieldEqual : field =ᵐ[volume.restrict region]
      vectorOfClasses (fun column => graph column.succ) :=
    ae_restrict_of_ae_restrict_of_subset hregionMiddle hequal
  let first : SpatialIndex → SpatialPoint → ℝ := fun column point => field point column
  have hfirstContinuous (column : SpatialIndex) : ContinuousOn (first column) region :=
    (EuclideanSpace.proj column).continuous.comp_continuousOn hcontinuous
  have hfirstEqual (column : SpatialIndex) : first column
      =ᵐ[volume.restrict region] graph column.succ := by
    have hvector := ae_restrict_of_ae_restrict_of_subset hregionOuter
      (vectorOfClasses_ae (fun column => graph column.succ))
    filter_upwards [hfieldEqual, hvector] with point hfield hvector
    have hentry := congrArg (fun vector : SpatialPoint => vector column) (hfield.trans hvector)
    simpa only [first, PiLp.toLp_apply] using hentry
  have hvalueLocal : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] function :=
    ae_restrict_of_ae_restrict_of_subset hregionOuter hvalue
  have hweak : HasWeakGradOn region function first :=
    ((EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph).mono hregionOuter).congr_ae
      hvalueLocal (fun column => (hfirstEqual column).symm)
  have hvalueIntegrable : IntegrableOn function region volume :=
    (((Lp.memLp (graph 0)).mono_measure
      (Measure.restrict_mono hregionOuter le_rfl)).integrable (by norm_num)).congr hvalueLocal
  have hfirstIntegrable (column : SpatialIndex) : IntegrableOn (first column) region volume :=
    (((Lp.memLp (graph column.succ)).mono_measure
      (Measure.restrict_mono hregionOuter le_rfl)).integrable (by norm_num)).congr
        (hfirstEqual column).symm
  have hderivative (point : SpatialPoint) (hpoint : point ∈ region) :
      HasFDerivAt function (gradCLM first point) point :=
    hasFDerivAt_of_continuous_weak_gradient isOpen_ball function first
      hvalueIntegrable hfirstIntegrable (hfunction.mono hregionOuter)
      hfirstContinuous hweak hpoint
  have hresult : ContDiffOn ℝ 1 function region := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun point hpoint => (hderivative point hpoint).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    apply (continuousOn_gradCLM hfirstContinuous).congr
    intro point hpoint
    exact (hderivative point hpoint).fderiv
  exact hresult

theorem contDiffOn_two_of_derivative_graph_geometric_excess
    (center : SpatialPoint) (radius scale rate bound exponent : ℝ)
    (hradius : 0 < radius) (hscale : 0 < scale) (hscaleSmall : scale < 1)
    (hrate : 0 < rate) (hrateSmall : rate < 1) (hbound : 0 ≤ bound)
    (hexponent : 0 < exponent) (hscaleExponent : scale ^ exponent = rate)
    (function : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 1 function (ball center (2 * radius)))
    (derivativeGraph : SpatialIndex → H1amb (ball center (2 * radius)))
    (hgraph : ∀ direction, derivativeGraph direction ∈ W12 (ball center (2 * radius)))
    (hvalue : ∀ direction,
      (derivativeGraph direction 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball center (2 * radius))] partialD direction function)
    (hexcess : ∀ direction point, point ∈ ball center radius → ∀ index : ℕ,
      rmsDeviation (volume.restrict (ball point (radius * scale ^ index)))
        (vectorOfClasses (fun column => derivativeGraph direction column.succ)) ≤
          bound * rate ^ index) :
    ContDiffOn ℝ 2 function (ball center ((1 - scale) * radius / 2)) := by
  let innerRadius := (1 - scale) * radius / 2
  let region := ball center innerRadius
  have hinnerLe : innerRadius ≤ radius := by
    dsimp only [innerRadius]
    nlinarith only [hradius, mul_pos hscale hradius]
  have hregionOuter : region ⊆ ball center (2 * radius) :=
    (ball_subset_ball hinnerLe).trans (ball_subset_ball (by linarith : radius ≤ 2 * radius))
  have hfirstC1 (direction : SpatialIndex) :
      ContDiffOn ℝ 1 (partialD direction function) region :=
    contDiffOn_one_of_graph_geometric_excess center radius scale rate bound exponent
      hradius hscale hscaleSmall hrate hrateSmall hbound hexponent hscaleExponent
      (partialD direction function)
      ((hfunction.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const)
      (derivativeGraph direction) (hgraph direction) (hvalue direction) (hexcess direction)
  have hfunctionDerivative (point : SpatialPoint) :
      fderiv ℝ function point = gradCLM (fun direction => partialD direction function) point := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro direction
    rw [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis direction = EuclideanSpace.single direction 1
      from EuclideanSpace.basisFun_apply (Fin 3) ℝ direction]
    change fderiv ℝ function point (EuclideanSpace.single direction 1) =
      gradCLM (fun direction => partialD direction function) point
        (EuclideanSpace.single direction 1)
    simpa only [gradCLM_apply_single, partialD]
  have hresult : ContDiffOn ℝ 2 function region := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨(hfunction.differentiableOn (by norm_num)).mono hregionOuter, by simp, ?_⟩
    apply (contDiffOn_gradCLM hfirstC1).congr
    intro point _
    exact hfunctionDerivative point
  exact hresult

end

end JSPPenrose.Campanato
