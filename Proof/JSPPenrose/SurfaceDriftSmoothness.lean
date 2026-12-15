import JSPPenrose.SurfaceFullCoefficients
import JSPPenrose.SurfaceLinearInteriorSmoothness
import JSPPenrose.SurfaceSmoothDriftEquation

/-!
The continuous representative of an actual surface drift variational
solution is smooth for smooth source data. All coordinate coefficients
and weak derivatives come from the same completed surface energy vector.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem surface_full_localWeakSol_congr {region : Set SurfacePoint}
    (hregion : MeasurableSet region)
    (firstA secondA : SurfacePoint → Fin 2 → Fin 2 → ℝ)
    (firstB secondB : SurfacePoint → Fin 2 → ℝ)
    (firstC secondC firstF secondF function : SurfacePoint → ℝ)
    (derivative : Fin 2 → SurfacePoint → ℝ)
    (hA : EqOn firstA secondA region) (hB : EqOn firstB secondB region)
    (hC : EqOn firstC secondC region)
    (hF : firstF =ᵐ[volume.restrict region] secondF)
    (hsolution : LocalWeakSol region firstA firstB firstC firstF function derivative) :
    LocalWeakSol region secondA secondB secondC secondF function derivative := by
  intro test htest hsupport hsubset
  have hprincipal (i j : Fin 2) :
      (∫ point in region, firstA point i j * derivative i point * partialD j test point) =
        ∫ point in region, secondA point i j * derivative i point * partialD j test point := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    rw [hA hpoint]
  have htransport (i : Fin 2) :
      (∫ point in region, firstB point i * derivative i point * test point) =
        ∫ point in region, secondB point i * derivative i point * test point := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    rw [hB hpoint]
  have hzeroth : (∫ point in region, firstC point * function point * test point) =
      ∫ point in region, secondC point * function point * test point := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    rw [hC hpoint]
  have hsource : (∫ point in region, firstF point * test point) =
      ∫ point in region, secondF point * test point := by
    apply integral_congr_ae
    filter_upwards [hF] with point hpoint
    rw [hpoint]
  simpa only [hprincipal, htransport, hzeroth, hsource] using hsolution test htest hsupport hsubset

end

end JSPPenrose.SurfaceCalculus

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceDriftSmoothnessInstance0 : MeasurableSpace M := borel M
local instance surfaceDriftSmoothnessInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceDriftSmoothnessInstance2 : MeasurableSpace S := borel S
local instance surfaceDriftSmoothnessInstance3 : BorelSpace S := ⟨rfl⟩

theorem H1.smooth_of_continuous_drift_representative (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ)
    (hpotential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (sourceFunction : smoothFunctions S)
    (hsource : (source : S → ℝ) =ᵐ[surface.inducedAreaMeasure data] sourceFunction)
    (value : H1 surface data) (representative : C(S, ℝ))
    (hrepresentative : (representative : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
      H1.valueMap surface data value)
    (hequation : ∀ test : H1 surface data,
      H1.shiftedDriftForm surface data potential hpotential.continuous field hfield shift value test =
        inner ℝ source (H1.valueMap surface data test)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ representative := by
  classical
  intro center
  let chart := extChartAt (𝓡 2) center
  let base := chart center
  have hbase : base ∈ chart.target := chart.map_source (mem_extChartAt_source center)
  obtain ⟨outer, houter, houterBall⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target center).mem_nhds hbase)
  let radius := outer / 4
  have hradius : 0 < radius := div_pos houter (by norm_num)
  have hwide : closedBall base (2 * radius) ⊆ chart.target := by
    apply subset_trans (closedBall_subset_ball ?_) houterBall
    dsimp [radius]
    linarith
  have htarget : closedBall base radius ⊆ chart.target :=
    (closedBall_subset_closedBall (by linarith)).trans hwide
  obtain ⟨cutoff, hcutoffSource, hcutoff, _⟩ :=
    EmbeddedSurface.exists_surfaceChart_cutoff center base radius (2 * radius)
      hradius (by linarith) hwide
  have hcutoffBall : ∀ point ∈ ball base radius, cutoff.val (chart.symm point) = 1 :=
    fun point hpoint => hcutoff point (ball_subset_closedBall hpoint)
  obtain ⟨measureBound, hmeasureBound, hmeasure⟩ :=
    surface.exists_surfaceChartInverse_domination data center (closedBall base radius)
      (isCompact_closedBall _ _) ⟨base, mem_closedBall_self hradius.le⟩ htarget
  have hdomination : Measure.map (EmbeddedSurface.surfaceChartInverse center)
      (volume.restrict (ball base radius)) ≤ measureBound • surface.inducedAreaMeasure data :=
    (Measure.map_mono (Measure.restrict_mono_set volume ball_subset_closedBall)
      (EmbeddedSurface.surfaceChartInverse_measurable center)).trans hmeasure
  have hquasi : QuasiMeasurePreserving (EmbeddedSurface.surfaceChartInverse center)
      (volume.restrict (ball base radius)) (surface.inducedAreaMeasure data) :=
    ⟨(EmbeddedSurface.surfaceChartInverse_measurable center).aemeasurable,
      Measure.absolutelyContinuous_of_le_smul hdomination⟩
  let localValue := H1.localValue surface data center cutoff hcutoffSource value
  let localDerivative := fun i => H1.localPartial surface data center cutoff hcutoffSource i value
  let localSource := fun point => surface.chartAreaDensity data center point * sourceFunction.val (chart.symm point)
  let coordinateRepresentative := fun point => representative (chart.symm point)
  have hsourceAE : (fun point => surface.chartAreaDensity data center point * source (chart.symm point))
      =ᵐ[volume.restrict (ball base radius)] localSource := by
    filter_upwards [hquasi.ae_eq_comp hsource, ae_restrict_mem isOpen_ball.measurableSet]
      with point hpoint hregion
    simp only [Function.comp_apply, EmbeddedSurface.surfaceChartInverse_of_mem_target center (htarget (ball_subset_closedBall hregion))]
      at hpoint
    change _ = surface.chartAreaDensity data center point * sourceFunction.val (chart.symm point)
    rw [hpoint]
  have hsourceMem : MemLp localSource 2 (volume.restrict (ball base radius)) :=
    (H1.principal_source_memLp surface data center base radius htarget measureBound hmeasureBound
      hdomination source).ae_eq hsourceAE
  have hvalueMem : MemLp (localValue : SurfacePoint → ℝ) 2 (volume.restrict (ball base radius)) :=
    (Lp.memLp _).mono_measure Measure.restrict_le_self
  have hderivativeMem (i : Fin 2) : MemLp (localDerivative i : SurfacePoint → ℝ) 2
      (volume.restrict (ball base radius)) := (Lp.memLp _).mono_measure Measure.restrict_le_self
  have hweak : HasWeakGradOn (ball base radius) localValue (fun i => localDerivative i) :=
    (localGraphValue_hasWeakGrad center cutoff hcutoffSource
      (H1.localGraph surface data center cutoff hcutoffSource value)).mono (subset_univ _)
  obtain ⟨operator, hprincipal, hdrift, hzeroth, hprincipalOrder, hlowerOrder⟩ :=
    surface.exists_surface_full_coefficient_extension data center (closedBall base radius)
      (isCompact_closedBall _ _) ⟨base, mem_closedBall_self hradius.le⟩ htarget
      potential hpotential field hfield shift
  have hlocal := H1.localWeakSol_of_shifted_drift surface data center cutoff hcutoffSource base radius
    htarget hcutoffBall measureBound hmeasureBound hdomination potential hpotential.continuous
    field hfield shift source value hequation
  have hoperatorWeak : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      localSource localValue (fun i => localDerivative i) := by
    apply SurfaceCalculus.surface_full_localWeakSol_congr isOpen_ball.measurableSet _ _ _ _ _ _ _ _ _ _
      (fun point hpoint => (hprincipal point (ball_subset_closedBall hpoint)).symm)
      (fun point hpoint => funext fun i => (hdrift point (ball_subset_closedBall hpoint) i).symm)
      (fun point hpoint => (hzeroth point (ball_subset_closedBall hpoint)).symm) hsourceAE hlocal
  let graph : H1amb (ball base radius) := WithLp.toLp 2
    (Fin.cons (hvalueMem.toLp localValue) (fun i => (hderivativeMem i).toLp (localDerivative i)))
  have hgraphSolution : IsLocalWeakSolution operator (ball base radius) graph (hsourceMem.toLp localSource) :=
    isLocalWeakSolution_of_localWeakSol operator hvalueMem hderivativeMem hsourceMem hweak hoperatorWeak
  have hlocalValueAE := H1.localValue_eq_intrinsic_pullback surface data center cutoff hcutoffSource
    base radius (ball_subset_closedBall.trans htarget) hcutoffBall measureBound hmeasureBound hdomination value
  have hgraphRepresentative : (graph 0 : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] coordinateRepresentative := by
    have hgraphValue : (graph 0 : SurfacePoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] localValue := hvalueMem.coeFn_toLp
    filter_upwards [hgraphValue, hlocalValueAE, hquasi.ae_eq_comp hrepresentative,
      ae_restrict_mem isOpen_ball.measurableSet] with point hgraphPoint hlocalPoint hrepPoint hregion
    simp only [Function.comp_apply, EmbeddedSurface.surfaceChartInverse_of_mem_target center (htarget (ball_subset_closedBall hregion))]
      at hrepPoint
    exact hgraphPoint.trans (hlocalPoint.trans hrepPoint.symm)
  have hcoordinateContinuous : ContinuousOn coordinateRepresentative (ball base radius) :=
    representative.continuous.continuousOn.comp
      ((continuousOn_extChartAt_symm center).mono (ball_subset_closedBall.trans htarget))
      (mapsTo_univ _ _)
  have hsourceSmooth : ∀ point ∈ ball base radius, ContDiffAt ℝ ∞ localSource point := by
    intro point hpoint
    have htargetPoint := htarget (ball_subset_closedBall hpoint)
    have hinverse := (contMDiffOn_extChartAt_symm (I:=𝓡 2) (n:=∞) center).contMDiffAt
      ((isOpen_extChartAt_target center).mem_nhds htargetPoint)
    exact (surface.chartAreaDensity_contDiffAt data center htargetPoint).mul
      ((sourceFunction.property.contMDiffAt.comp point hinverse).contDiffAt)
  have hcoordinateSmooth := SurfaceCalculus.contDiffOn_infty_of_surface_full_linear_weak_solution
    operator ((Classical.choice (hprincipalOrder 1)).toIsC1Coeff (by omega))
    (fun order => (Classical.choice (hprincipalOrder (order + 1))).toIsWkInftyCoeff)
    (fun order => Classical.choice (hlowerOrder order)) base radius graph (hsourceMem.toLp localSource)
    hgraphSolution localSource hsourceSmooth hsourceMem.coeFn_toLp
    coordinateRepresentative hcoordinateContinuous hgraphRepresentative
  have hsmoothAt : ContDiffAt ℝ ∞ coordinateRepresentative base :=
    hcoordinateSmooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hradius))
  have hcomposition : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (coordinateRepresentative ∘ chart) center :=
    hsmoothAt.comp_contMDiffAt (contMDiffAt_extChartAt (I := 𝓡 2) (x := center))
  apply hcomposition.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I:=𝓡 2) center).mem_nhds (mem_extChartAt_source (I:=𝓡 2) center)]
    with point hpoint
  change representative point = representative (chart.symm (chart point))
  rw [chart.left_inv hpoint]

theorem H1.smooth_classical_of_continuous_drift_representative (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ)
    (hpotential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (sourceFunction : smoothFunctions S)
    (hsource : (source : S → ℝ) =ᵐ[surface.inducedAreaMeasure data] sourceFunction)
    (value : H1 surface data) (representative : C(S, ℝ))
    (hrepresentative : (representative : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
      H1.valueMap surface data value)
    (hequation : ∀ test : H1 surface data,
      H1.shiftedDriftForm surface data potential hpotential.continuous field hfield shift value test =
        inner ℝ source (H1.valueMap surface data test)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ representative ∧
      ∀ point, surface.surfaceDriftOperator data potential field representative point +
        shift * representative point = sourceFunction.val point := by
  have hsmooth := H1.smooth_of_continuous_drift_representative surface data potential hpotential
    field hfield shift source sourceFunction hsource value representative hrepresentative hequation
  exact ⟨hsmooth, H1.classical_equation_of_smooth_representative surface data potential hpotential
    field hfield shift source sourceFunction hsource value ⟨representative, hsmooth⟩
      hrepresentative hequation⟩

end

end JSPPenrose.SurfaceEnergy
