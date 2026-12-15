module

public import JSPPenrose.ShearedScalarWeakForm
public import JSPPenrose.ReflectedCoefficientExtension
public import JSPPenrose.ScalarInteriorH2

/-!
The intrinsic homogeneous-Neumann scalar equation produces a local weak
solution after the proved boundary shear and even reflection. Compact
coefficient extension supplies a fixed Lipschitz elliptic operator.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold NNReal ENNReal

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem exists_reflected_operator_of_compact_coefficient
    {dimension : ℕ} (normal : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (hregular : ∀ row column, ContDiffOn ℝ 1 (fun point => matrix point row column)
      (Metric.closedBall base radius ∩ {point | 0 ≤ point normal}))
    (ellipticity bound : ℝ) (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (hentries : ∀ point ∈ Metric.closedBall base radius ∩ {point | 0 ≤ point normal},
      ∀ row column, |matrix point row column| ≤ bound)
    (helliptic : ∀ point ∈ Metric.closedBall base radius ∩ {point | 0 ≤ point normal},
      ∀ vector : Fin dimension → ℝ, ellipticity * ∑ row, vector row ^ 2 ≤
        ∑ row, ∑ column, matrix point row column * vector row * vector column)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ Metric.closedBall base radius, point normal = 0 → matrix point row column = 0) :
    ∃ extension : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ,
      ∃ operator : FullEllipticOp dimension,
        Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
        operator.a = reflectedMatrix normal extension ∧
        operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
        ∀ point ∈ Metric.closedBall base radius ∩ {point | 0 ≤ point normal},
          extension point = matrix point := by
  obtain ⟨lipschitz, hlipschitz⟩ :=
    exists_entry_lipschitz_of_contDiffOn_halfBall normal base radius matrix hregular
  obtain ⟨extension, hequal, hglobalLipschitz, hglobalBound, hglobalElliptic, hglobalMixed⟩ :=
    exists_global_upper_coefficient_extension normal base hbase radius hradius matrix
      lipschitz hlipschitz ellipticity bound hentries helliptic hmixed
  have hentryGlobal : ∀ point, 0 ≤ point normal →
      ∀ row column, |extension point row column| ≤ bound :=
    fun point _ row column => hglobalBound point row column
  have hellipticGlobal : ∀ point, 0 ≤ point normal → ∀ vector : Fin dimension → ℝ,
      ellipticity * ∑ row, vector row ^ 2 ≤
        ∑ row, ∑ column, extension point row column * vector row * vector column :=
    fun point _ vector => hglobalElliptic point vector
  have hlipschitzGlobal : ∀ row column, ∀ first, 0 ≤ first normal →
      ∀ second, 0 ≤ second normal →
      |extension first row column - extension second row column| ≤
        (lipschitz : ℝ) * ‖first - second‖ := by
    intro row column first _ second _
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
      (hglobalLipschitz row column).dist_le_mul first second
  let operator := reflectedFullOp normal extension ellipticity bound lipschitz hellipticity
    hbound lipschitz.coe_nonneg hentryGlobal hellipticGlobal hlipschitzGlobal hglobalMixed
  refine ⟨extension, operator, ?_, rfl, rfl, rfl, hequal⟩
  exact ⟨reflectedFullOp_isLipCoeff normal extension ellipticity bound lipschitz hellipticity
    hbound lipschitz.coe_nonneg hentryGlobal hellipticGlobal hlipschitzGlobal hglobalMixed⟩

end JSPPenrose.NeumannReflection

namespace JSPPenrose.BoundaryPoint

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem reflected_L2_of_compact_halfSpace_regular
    (base : SpatialPoint) (hbase : base 0 = 0) (radius : ℝ)
    (function source : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ Metric.closedBall base radius, 0 ≤ point 0 →
      ContDiffWithinAt ℝ 2 function (range (𝓡∂ 3)) point)
    (hsource : ContinuousOn source
      (Metric.closedBall base radius ∩ {point | 0 ≤ point 0})) :
    MemLp (evenExtension 0 function) 2 (volume.restrict (Metric.ball base radius)) ∧
      (∀ index, MemLp (gradientExtension 0 (fun coordinate => partialD coordinate function) index)
        2 (volume.restrict (Metric.ball base radius))) ∧
      MemLp (evenExtension 0 source) 2 (volume.restrict (Metric.ball base radius)) := by
  let compact : Set SpatialPoint := Metric.closedBall base radius ∩ {point | 0 ≤ point 0}
  let region : Set SpatialPoint := Metric.ball base radius ∩ upperHalfSpace (0 : SpatialIndex)
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hregion : MeasurableSet region := Metric.isOpen_ball.measurableSet.inter
    (measurableSet_upperHalfSpace 0)
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨Metric.ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    have hpositive : 0 < point 0 := hpoint.2
    exact hpositive.le
  have hfunctionContinuous : ContinuousOn function compact := by
    intro point hpoint
    apply (hfunction point hpoint.1 hpoint.2).continuousWithinAt.mono
    intro other hother
    simpa only [range_modelWithCornersEuclideanHalfSpace] using hother.2
  have hvalue := JSPPenrose.memLp_two_of_continuousOn_compact hregion hcompact hsubset hfunctionContinuous
  have hgradient (index : SpatialIndex) : MemLp (partialD index function) 2 (volume.restrict region) := by
    let derivative : SpatialPoint → ℝ := fun point =>
      fderivWithin ℝ function (range (𝓡∂ 3)) point (spatialDirection index)
    have hderivative : ContinuousOn derivative compact := by
      intro point hpoint
      apply (((hfunction point hpoint.1 hpoint.2).fderivWithin_right
        (𝓡∂ 3).uniqueDiffOn (m := 1) (by norm_num)
        (by simpa only [range_modelWithCornersEuclideanHalfSpace] using hpoint.2)).clm_apply
          contDiffWithinAt_const).continuousWithinAt.mono
      intro other hother
      simpa only [range_modelWithCornersEuclideanHalfSpace] using hother.2
    have hderivativeL2 := JSPPenrose.memLp_two_of_continuousOn_compact hregion hcompact hsubset hderivative
    have hequal : derivative =ᵐ[volume.restrict region] partialD index function := by
      filter_upwards [ae_restrict_mem hregion] with point hpoint
      change fderivWithin ℝ function (range (𝓡∂ 3)) point (spatialDirection index) = _
      rw [fderivWithin_of_mem_nhds (modelHalfSpace_mem_nhds_of_positive hpoint.2)]
      rfl
    exact hderivativeL2.ae_eq hequal
  exact ⟨memLp_signedExtension_on_ball 0 1 radius base hbase hvalue,
    fun index => memLp_signedExtension_on_ball 0 (reflectionSign 0 index) radius base hbase (hgradient index),
    memLp_signedExtension_on_ball 0 1 radius base hbase
      (JSPPenrose.memLp_two_of_continuousOn_compact hregion hcompact hsubset hsource)⟩

theorem sheared_scalar_localWeakSol
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (base : SpatialPoint) (hbase : base 0 = 0) (radius : ℝ)
    (hregion : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 → point ∈ change.source)
    (function source : M → ℝ)
    (hfunction : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
        (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hequation : ∀ point ∈ Metric.ball base radius, 0 < point 0 →
      -data.laplacian function (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) =
        source (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hneumann : ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ Metric.ball base radius →
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0)
    (extension : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (operator : FullEllipticOp 3)
    (hprincipal : operator.a = reflectedMatrix 0 extension)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hextension : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 → ∀ row column,
      extension point row column =
        weightedInverseMetric
          (BoundaryShear.pulledBackMetric 0
            (BoundaryShear.boundaryCoefficient 0
              (fun other => (metricInBoundaryCoordinates center data other)⁻¹))
            (metricInBoundaryCoordinates center data)) point column row)
    (hgradient : ∀ index, MemLp
      (gradientExtension 0 (fun coordinate => partialD coordinate
        (function ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))) index) 2
      (volume.restrict (Metric.ball base radius)))
    (hsource : MemLp (evenExtension 0 (fun point =>
      Real.sqrt ((BoundaryShear.pulledBackMetric 0
        (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹))
        (metricInBoundaryCoordinates center data) point).det) *
      source (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))) 2
      (volume.restrict (Metric.ball base radius))) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let scalar := function ∘ shearParametrization center coefficient
    let forcing := fun point => Real.sqrt (metric point).det * source (shearParametrization center coefficient point)
    LocalWeakSol (Metric.ball base radius) operator.a operator.b operator.c
      (evenExtension 0 forcing) (evenExtension 0 scalar)
      (gradientExtension 0 (fun index => partialD index scalar)) := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let scalar := function ∘ shearParametrization center coefficient
  let forcing := fun point => Real.sqrt (metric point).det * source (shearParametrization center coefficient point)
  apply localWeakSol_reflected_of_residual 0 radius base hbase extension
    (fun index => partialD index scalar) scalar forcing operator hprincipal htransport hzeroth hgradient
  · exact fun column => flux_integrableOn_halfBall_of_reflected_L2 0 radius base hbase extension
      (fun index => partialD index scalar) operator hprincipal hgradient column
  · exact source_integrableOn_halfBall_of_reflected_L2 0 radius base hbase hsource
  · intro test htest hsupport hsubset
    have hidentity := (integral_sheared_scalar_equation_test center data change hformula hforward
      hinverse hcoefficient hmaps function source test (htest.of_le (by simp)) hsupport
      (fun point hpoint hnonnegative => hregion point (hsubset hpoint) hnonnegative)
      (fun point hpoint hnonnegative => hfunction point (hsubset hpoint) hnonnegative)
      (fun point hpoint hpositive => hequation point (hsubset hpoint) hpositive)
      (fun point hpointSource hpointSupport => hneumann point hpointSource (hsubset hpointSupport))).2
    change (∫ point in upperHalfSpace (0 : SpatialIndex),
      (∑ column, (∑ row, weightedInverseMetric metric point column row *
        partialD row scalar point) * partialD column test point) - forcing point * test point) = 0 at hidentity
    have hequal (point : SpatialPoint) (hpositive : point ∈ upperHalfSpace (0 : SpatialIndex)) :
        (∑ column, (∑ row, extension point row column * partialD row scalar point) *
          partialD column test point) - forcing point * test point =
        (∑ column, (∑ row, weightedInverseMetric metric point column row *
          partialD row scalar point) * partialD column test point) - forcing point * test point := by
      by_cases hpoint : point ∈ tsupport test
      · congr 1
        apply Finset.sum_congr rfl
        intro column _
        congr 1
        apply Finset.sum_congr rfl
        intro row _
        rw [hextension point (hsubset hpoint) hpositive.le row column]
      · have hzero (column : SpatialIndex) : partialD column test point = 0 := by
          unfold partialD
          rw [fderiv_of_notMem_tsupport ℝ hpoint]
          simp
        simp only [hzero, mul_zero, Finset.sum_const_zero]
    exact (setIntegral_congr_fun (measurableSet_upperHalfSpace 0) hequal).trans hidentity

theorem sheared_scalar_isLocalWeakSolution
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (base : SpatialPoint) (hbase : base 0 = 0) (radius : ℝ)
    (hregion : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 → point ∈ change.source)
    (function source : M → ℝ)
    (hfunction : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
        (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hscalar : ContDiffOn ℝ 1
      (function ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
      (Metric.closedBall base radius ∩ {point | 0 ≤ point 0}))
    (hequation : ∀ point ∈ Metric.ball base radius, 0 < point 0 →
      -data.laplacian function (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) =
        source (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hneumann : ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ Metric.ball base radius →
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0)
    (extension : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (operator : FullEllipticOp 3)
    (hprincipal : operator.a = reflectedMatrix 0 extension)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hextension : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 → ∀ row column,
      extension point row column =
        weightedInverseMetric
          (BoundaryShear.pulledBackMetric 0
            (BoundaryShear.boundaryCoefficient 0
              (fun other => (metricInBoundaryCoordinates center data other)⁻¹))
            (metricInBoundaryCoordinates center data)) point column row)
    (hvalue : MemLp (evenExtension 0
      (function ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))) 2
      (volume.restrict (Metric.ball base radius)))
    (hgradient : ∀ index, MemLp
      (gradientExtension 0 (fun coordinate => partialD coordinate
        (function ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))) index) 2
      (volume.restrict (Metric.ball base radius)))
    (hsource : MemLp (evenExtension 0 (fun point =>
      Real.sqrt ((BoundaryShear.pulledBackMetric 0
        (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹))
        (metricInBoundaryCoordinates center data) point).det) *
      source (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))) 2
      (volume.restrict (Metric.ball base radius))) :
    IsLocalWeakSolution operator (Metric.ball base radius)
      (WithLp.toLp 2 (Fin.cons (hvalue.toLp _) fun index => (hgradient index).toLp _)
        : H1amb (Metric.ball base radius))
      (hsource.toLp _) := by
  apply isLocalWeakSolution_of_localWeakSol operator hvalue hgradient hsource
  · exact hasWeakGradOn_evenExtension_halfBall 0 radius base hbase hscalar
  · exact sheared_scalar_localWeakSol center data change hformula hforward hinverse hcoefficient
      hmaps base hbase radius hregion function source hfunction hequation hneumann extension operator
      hprincipal htransport hzeroth hextension hgradient hsource

end JSPPenrose.BoundaryPoint
