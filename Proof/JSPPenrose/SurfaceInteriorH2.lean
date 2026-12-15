import JSPPenrose.SurfaceEllipticExtension
import EllipticPdes.Regularity.Local.InteriorH2
import EllipticPdes.Embedding.GagliardoNirenberg

/-!
The actual two-dimensional surface principal equation gives local H2
weak derivatives, with constants selected before the solution and source.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem surface_localWeakSol_congr_principal {region : Set SurfacePoint}
    (hregion : MeasurableSet region) (first second : MetricField)
    (source function : SurfacePoint → ℝ) (derivative : Fin 2 → SurfacePoint → ℝ)
    (hprincipal : EqOn first second region)
    (hsolution : LocalWeakSol region first (fun _ _ => 0) (fun _ => 0) source function derivative) :
    LocalWeakSol region second (fun _ _ => 0) (fun _ => 0) source function derivative := by
  intro test htest hsupport hsubset
  have hweak := hsolution test htest hsupport hsubset
  have hprincipalIntegral (row column : Fin 2) :
      (∫ point in region, second point row column * derivative row point * partialD column test point) =
        ∫ point in region, first point row column * derivative row point * partialD column test point := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    rw [hprincipal hpoint]
  simpa only [hprincipalIntegral] using hweak

theorem surface_hasWeakGradOn_of_second_derivatives {region : Set SurfacePoint}
    (_hregion : MeasurableSet region) (value : EucL2 2)
    (second : Fin 2 → L2D region)
    (hsecond : ∀ index, HasWeakDerivOn region index (restrictL2 value) (second index)) :
    HasWeakGradOn region value (fun index => second index) := by
  intro test htest hsupport hsubset index
  have hweak := hsecond index test htest hsupport hsubset
  have hvalue : (∫ point in region, restrictL2 (Ω := region) value point * partialD index test point) =
      ∫ point in region, value point * partialD index test point := by
    apply integral_congr_ae
    filter_upwards [coeFn_restrictL2 (Ω := region) value] with point hpoint
    rw [hpoint]
  rwa [hvalue] at hweak

end

end JSPPenrose.SurfaceCalculus

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

omit [T2Space M] [T2Space S] in
theorem exists_surface_interior_H2_estimate (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (base : SurfacePoint) (radius : ℝ)
    (hradius : 0 < radius) (htarget : closedBall base radius ⊆ (extChartAt (𝓡 2) center).target)
    (compact : Set SurfacePoint) (hcompact : IsCompact compact)
    (hsubset : compact ⊆ ball base radius) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : EucL2 2) (derivative : Fin 2 → EucL2 2),
      HasWeakGradOn (ball base radius) function (fun i => derivative i) →
      ∀ (source : SurfacePoint → ℝ) (hsource : MemLp source 2 (volume.restrict (ball base radius))),
        LocalWeakSol (ball base radius)
          (SurfaceCalculus.weightedInverseMetric (surface.surfaceChartMetric data center))
          (fun _ _ => 0) (fun _ => 0) source function (fun i => derivative i) →
        ∀ first second : Fin 2, ∃ value : L2D compact,
          HasWeakDerivOn compact first (restrictL2 (derivative second)) value ∧
          ‖value‖ ≤ constant * (‖hsource.toLp source‖ +
            ‖restrictL2 (Ω := ball base radius) function‖) := by
  obtain ⟨coefficient, neighborhood, ellipticity, bounds, hsmooth, _hsupport,
    _hneighborhoodOpen, hneighborhood, _hneighborhoodCompact, _hneighborhoodTarget,
    hequal, helliptic, hbounds, hbound⟩ :=
    surface.exists_surfaceChart_elliptic_extension data center (closedBall base radius)
      (isCompact_closedBall base radius) ⟨base, mem_closedBall_self hradius.le⟩ htarget
  let operator : FullEllipticOp 2 := SurfaceCalculus.fullOpOfSurfaceMatrix coefficient hsmooth
    ellipticity helliptic bounds hbounds hbound
  have hcoefficients : IsC1Coeff operator.toEllipticCoeff :=
    SurfaceCalculus.surfaceMatrix_isC1Coeff operator.toEllipticCoeff coefficient rfl
      hsmooth bounds hbounds hbound
  obtain ⟨constant, hconstant, hestimate⟩ := interior_H2_estimate_W12 (n := 1)
    operator isOpen_ball hcoefficients hcompact hsubset
  refine ⟨constant, hconstant, ?_⟩
  intro function derivative hweak source hsource hsolution first second
  let functionClass := restrictL2 (Ω := ball base radius) function
  let derivativeClass := fun i => restrictL2 (Ω := ball base radius) (derivative i)
  let graph : H1amb (ball base radius) :=
    WithLp.toLp 2 (Fin.cons functionClass derivativeClass)
  have hfunctionMem : MemLp (function : SurfacePoint → ℝ) 2 (volume.restrict (ball base radius)) :=
    (Lp.memLp function).mono_measure Measure.restrict_le_self
  have hderivativeMem (i : Fin 2) : MemLp (derivative i : SurfacePoint → ℝ) 2
      (volume.restrict (ball base radius)) :=
    (Lp.memLp (derivative i)).mono_measure Measure.restrict_le_self
  have hgraphEqual : graph = WithLp.toLp 2 (Fin.cons (hfunctionMem.toLp function)
      (fun i => (hderivativeMem i).toLp (derivative i))) := by
    rw [WithLp.ext_iff]
    funext index
    refine Fin.cases ?_ (fun i => ?_) index
    · apply Lp.ext
      exact Filter.EventuallyEq.trans (coeFn_restrictL2 function) hfunctionMem.coeFn_toLp.symm
    · apply Lp.ext
      exact Filter.EventuallyEq.trans (coeFn_restrictL2 (derivative i)) (hderivativeMem i).coeFn_toLp.symm
  have hweakExtended : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      source function (fun i => derivative i) := by
    apply SurfaceCalculus.surface_localWeakSol_congr_principal isOpen_ball.measurableSet
      (SurfaceCalculus.weightedInverseMetric (surface.surfaceChartMetric data center)) coefficient
      source function (fun i => derivative i) _ hsolution
    intro point hpoint
    exact (hequal (hneighborhood (ball_subset_closedBall hpoint))).symm
  have hsolutionGraph : IsLocalWeakSolution operator (ball base radius) graph (hsource.toLp source) := by
    rw [hgraphEqual]
    exact isLocalWeakSolution_of_localWeakSol operator hfunctionMem hderivativeMem hsource hweak hweakExtended
  obtain ⟨value, hvalue, hvalueBound⟩ := hestimate graph (hsource.toLp source) hsolutionGraph first second
  have hrestriction : restrictL2 (Ω := compact)
      (extendL2 isOpen_ball.measurableSet (graph second.succ)) =
        restrictL2 (Ω := compact) (derivative second) := by
    apply Lp.ext
    filter_upwards [coeFn_restrictL2 (Ω := compact)
      (extendL2 isOpen_ball.measurableSet (graph second.succ)),
      coeFn_restrictL2 (Ω := compact) (derivative second),
      ae_restrict_of_ae (s := compact) (coeFn_extendL2 isOpen_ball.measurableSet (graph second.succ)),
      ae_restrict_of_ae_restrict_of_subset hsubset (coeFn_restrictL2 (Ω := ball base radius)
        (derivative second)), ae_restrict_mem hcompact.measurableSet]
      with point hleft hright hextended hinner hpoint
    rw [hleft, hextended, indicator_of_mem (hsubset hpoint)]
    change derivativeClass second point = _
    exact hinner.trans hright.symm
  refine ⟨value, ?_, ?_⟩
  · rwa [hrestriction] at hvalue
  · exact hvalueBound

end

end JSPPenrose.EmbeddedSurface
