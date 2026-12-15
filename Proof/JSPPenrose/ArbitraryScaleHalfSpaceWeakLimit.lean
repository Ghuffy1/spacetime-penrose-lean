module

public import JSPPenrose.ShearedWeakCoordinateModel
public import JSPPenrose.C1VanishingLift

/-!
The corrected half-space equation passes to a compact C1 limit at any
finite normalization scale. The source retains the fixed Neumann lift,
the regularizer, and the Laplacian correction at the limiting scale.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev EllipticPdes.Regularity
open NeumannReflection

namespace RegularizedNorm

theorem shiftedWeightedCoordinateSourceWithin_tendstoUniformlyOn
    {compact : Set SpatialPoint} (hcompact : IsCompact compact) (hunique : UniqueDiffOn ℝ compact)
    (coefficient : TensorField) (weight regularizer forcing lift : SpatialPoint → ℝ)
    (hcoefficient : ContinuousOn coefficient compact)
    (hweight : ContinuousOn weight compact) (hregularizer : ContinuousOn regularizer compact)
    (hforcing : ContinuousOn forcing compact) (hlift : ContDiffOn ℝ 1 lift compact)
    (sequence : ℕ → SpatialPoint → ℝ) (limit : SpatialPoint → ℝ)
    (hsequence : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (sequence index) compact)
    (hlimit : ContDiffOn ℝ 1 limit compact)
    (scales : ℕ → ℝ) (limitScale : ℝ) (hscales : Tendsto scales atTop (𝓝 limitScale))
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ (sequence index) compact)
      (fderivWithin ℝ limit compact) atTop compact) :
    TendstoUniformlyOn
      (fun index => shiftedWeightedCoordinateSourceWithin compact coefficient weight regularizer forcing
        lift (sequence index) (scales index))
      (shiftedWeightedCoordinateSourceWithin compact coefficient weight regularizer forcing
        lift limit limitScale) atTop compact := by
  let family (point : SpatialPoint) (jet : (SpatialPoint →L[ℝ] ℝ) × ℝ) : ℝ :=
    weight point * Real.sqrt
      (⟪Elliptic.matrixCLM (coefficient point)
          ((InnerProductSpace.toDual ℝ SpatialPoint).symm
            (jet.1 + jet.2 • fderivWithin ℝ lift compact point)),
        (InnerProductSpace.toDual ℝ SpatialPoint).symm
          (jet.1 + jet.2 • fderivWithin ℝ lift compact point)⟫ +
        (jet.2 * regularizer point) ^ 2) + jet.2 * forcing point
  have hliftDerivative : ContinuousOn (fderivWithin ℝ lift compact) compact :=
    hlift.continuousOn_fderivWithin hunique le_rfl
  have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hmatrixOn : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) =>
        Elliptic.matrixCLM (coefficient pair.1)) (compact ×ˢ univ) :=
    hmatrix.comp_continuousOn (hcoefficient.comp continuousOn_fst (fun _ h => h.1))
  have hliftOn : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) => fderivWithin ℝ lift compact pair.1)
      (compact ×ˢ univ) := hliftDerivative.comp continuousOn_fst (fun _ h => h.1)
  have hjet : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) =>
        pair.2.1 + pair.2.2 • fderivWithin ℝ lift compact pair.1) (compact ×ˢ univ) :=
    ((continuous_fst.comp continuous_snd).continuousOn).add
      (((continuous_snd.comp continuous_snd).continuousOn).smul hliftOn)
  have hvector := (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn hjet
  have hweightOn : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) => weight pair.1)
      (compact ×ˢ univ) := hweight.comp continuousOn_fst (fun _ h => h.1)
  have hregularizerOn : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) => regularizer pair.1)
      (compact ×ˢ univ) := hregularizer.comp continuousOn_fst (fun _ h => h.1)
  have hforcingOn : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) => forcing pair.1)
      (compact ×ˢ univ) := hforcing.comp continuousOn_fst (fun _ h => h.1)
  have hfamily : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) => family pair.1 pair.2)
      (compact ×ˢ univ) := by
    exact (hweightOn.mul
      ((((hmatrixOn.clm_apply hvector).inner hvector).add
        ((((continuous_snd.comp continuous_snd).continuousOn).mul
          hregularizerOn).pow 2)).sqrt)).add
      (((continuous_snd.comp continuous_snd).continuousOn).mul
        hforcingOn)
  have hjets : TendstoUniformlyOn
      (fun index point => (fderivWithin ℝ (sequence index) compact point, scales index))
      (fun point => (fderivWithin ℝ limit compact point, limitScale)) atTop compact := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hderivatives epsilon hepsilon,
      Metric.tendsto_nhds.mp hscales epsilon hepsilon] with index hderivative hscale
    intro point hpoint
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hderivative point hpoint, by rwa [dist_comm]⟩
  have hlimitJet : ContinuousOn
      (fun point => (fderivWithin ℝ limit compact point, limitScale)) compact :=
    (hlimit.continuousOn_fderivWithin hunique le_rfl).prodMk continuousOn_const
  have hfamilyLimit := tendstoUniformlyOn_continuous_family hcompact family hfamily hlimitJet hjets
  have hshiftedDerivative (function : SpatialPoint → ℝ) (hfunction : ContDiffOn ℝ 1 function compact)
      (scale : ℝ) (point : SpatialPoint) (hpoint : point ∈ compact) :
      fderivWithin ℝ (fun other => function other + scale * lift other) compact point =
        fderivWithin ℝ function compact point + scale • fderivWithin ℝ lift compact point := by
    rw [fderivWithin_fun_add (hunique point hpoint)
      (hfunction.differentiableOn one_ne_zero point hpoint)
      ((hlift.differentiableOn one_ne_zero point hpoint).const_mul scale),
      fderivWithin_const_mul (hunique point hpoint)
        (hlift.differentiableOn one_ne_zero point hpoint)]
  apply (hfamilyLimit.congr_right (fun point hpoint => by
    simp only [family, shiftedWeightedCoordinateSourceWithin, weightedCoordinateSourceWithin,
      metricValue, gradientWithin, hshiftedDerivative limit hlimit limitScale point hpoint])).congr
  filter_upwards [hsequence] with index hindex
  intro point hpoint
  simp only [family, shiftedWeightedCoordinateSourceWithin, weightedCoordinateSourceWithin,
    metricValue, gradientWithin, hshiftedDerivative (sequence index) hindex (scales index) point hpoint]

end RegularizedNorm

theorem compact_C1_convergence_add_fixed_lift
    (compact : Set SpatialPoint) (_hcompact : IsCompact compact) (hunique : UniqueDiffOn ℝ compact)
    (sequence : ℕ → SpatialPoint → ℝ) (limit lift : SpatialPoint → ℝ)
    (hsequence : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (sequence index) compact)
    (hlift : ContDiffOn ℝ 1 lift compact) (scale : ℝ)
    (hvalues : TendstoUniformlyOn sequence limit atTop compact)
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ (sequence index) compact)
      (fderivWithin ℝ limit compact) atTop compact)
    (hlimit : ContDiffOn ℝ 1 limit compact) :
    TendstoUniformlyOn (fun index point => sequence index point + scale * lift point)
      (fun point => limit point + scale * lift point) atTop compact ∧
      TendstoUniformlyOn
        (fun index => fderivWithin ℝ (fun point => sequence index point + scale * lift point) compact)
        (fderivWithin ℝ (fun point => limit point + scale * lift point) compact) atTop compact := by
  have hfixedValue : TendstoUniformlyOn (fun _ : ℕ => fun point => scale * lift point)
      (fun point => scale * lift point) atTop compact := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hepsilon
  have hfixedDerivative : TendstoUniformlyOn
      (fun _ : ℕ => fun point => scale • fderivWithin ℝ lift compact point)
      (fun point => scale • fderivWithin ℝ lift compact point) atTop compact := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hepsilon
  have hformula (function : SpatialPoint → ℝ) (hfunction : ContDiffOn ℝ 1 function compact)
      (point : SpatialPoint) (hpoint : point ∈ compact) :
      fderivWithin ℝ (fun other => function other + scale * lift other) compact point =
        fderivWithin ℝ function compact point + scale • fderivWithin ℝ lift compact point := by
    rw [fderivWithin_fun_add (hunique point hpoint)
      (hfunction.differentiableOn one_ne_zero point hpoint)
      ((hlift.differentiableOn one_ne_zero point hpoint).const_mul scale),
      fderivWithin_const_mul (hunique point hpoint) (hlift.differentiableOn one_ne_zero point hpoint)]
  refine ⟨hvalues.add hfixedValue, ?_⟩
  apply ((hderivatives.add hfixedDerivative).congr_right
    (fun point hpoint => (hformula limit hlimit point hpoint).symm)).congr
  filter_upwards [hsequence] with index hindex
  exact fun point hpoint => (hformula (sequence index) hindex point hpoint).symm

namespace BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem add_lift_neumann_at
    (data : SmoothInitialData M) (corrected lift : M → ℝ) (scale : ℝ) (point : BoundaryPoint M)
    (hcorrected : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) corrected point.val)
    (hlift : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) lift point.val)
    (hcorrectedNeumann : mvfderiv (I := 𝓡∂ 3) corrected point.val (data.boundaryUnitNormal.value point) = 0)
    (hliftNeumann : mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1) :
    mvfderiv (I := 𝓡∂ 3) (fun other => corrected other + scale * lift other) point.val
      (data.boundaryUnitNormal.value point) = -scale := by
  have hscaled := congrArg
    (fun differential : SpatialTangent point.val →L[ℝ] ℝ => differential (data.boundaryUnitNormal.value point))
    (affine_mvfderiv hlift 0 scale)
  have hscaled' : mvfderiv (I := 𝓡∂ 3) (fun other => scale * lift other) point.val
      (data.boundaryUnitNormal.value point) = -scale := by
    simpa only [zero_add, smul_apply, smul_eq_mul, hliftNeumann, mul_neg, mul_one] using hscaled
  let normal : SpatialTangent point.val := data.boundaryUnitNormal.value point
  have hderivative := mvfderiv_fun_add (g := corrected) (g' := fun other => scale * lift other)
    hcorrected (mdifferentiableAt_const.mul hlift)
  have hvalue := congrArg (fun differential : SpatialTangent point.val →L[ℝ] ℝ =>
    differential normal) hderivative
  change mvfderiv (I := 𝓡∂ 3) (fun other => corrected other + scale * lift other) point.val normal =
    mvfderiv (I := 𝓡∂ 3) corrected point.val normal +
      mvfderiv (I := 𝓡∂ 3) (fun other => scale * lift other) point.val normal at hvalue
  exact hvalue.trans (by rw [hcorrectedNeumann, hscaled', zero_add])

theorem restored_limit_contMDiff_and_neumann
    (data : SmoothInitialData M) (corrected lift : M → ℝ) (scale : ℝ)
    (hcorrected : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 corrected)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 lift)
    (hcorrectedNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) corrected point.val (data.boundaryUnitNormal.value point) = 0)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fun point => corrected point + scale * lift point) ∧
      ∀ point : BoundaryPoint M,
        mvfderiv (I := 𝓡∂ 3) (fun other => corrected other + scale * lift other) point.val
          (data.boundaryUnitNormal.value point) = -scale := by
  refine ⟨hcorrected.add (contMDiff_const.mul hlift), ?_⟩
  intro point
  exact add_lift_neumann_at data corrected lift scale point
    (hcorrected.mdifferentiableAt one_ne_zero) (hlift.mdifferentiableAt one_ne_zero)
    (hcorrectedNeumann point) (hliftNeumann point)

theorem liftedShearedSource_one
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (coefficient : SpatialPoint → SpatialPoint)
    (corrected drift regularizer forcing lift : M → ℝ) (point : SpatialPoint) :
    liftedShearedSource center data coefficient corrected drift regularizer forcing lift 1 point =
      Real.sqrt (BoundaryShear.pulledBackMetric 0 coefficient
        (metricInBoundaryCoordinates center data) point).det *
        data.regularizedLaplacianSource (fun other => corrected other + lift other)
          drift regularizer forcing (shearParametrization center coefficient point) +
      Real.sqrt (BoundaryShear.pulledBackMetric 0 coefficient
        (metricInBoundaryCoordinates center data) point).det *
        data.laplacian lift (shearParametrization center coefficient point) := by
  simp only [liftedShearedSource, one_mul, mul_add]


theorem lifted_sheared_halfSpace_residual_of_C1_limit_at_scale
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (base : SpatialPoint) (hbase : base 0 = 0) {radius : ℝ} (hradius : 0 < radius)
    (hpatch : Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0} ⊆ change.source)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (scales : ℕ → ℝ) (limitScale : ℝ) (hscales : Tendsto scales atTop (𝓝 limitScale))
    (hsequence : ∀ᶠ index in atTop, ∀ point ∈
      Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0},
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index)
        (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hlimitIntrinsic : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit)
    (hlimit : ContDiffOn ℝ 1
      (limit ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ
        (sequence index ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
        (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
      (fderivWithin ℝ
        (limit ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
        (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
      atTop (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hequation : ∀ᶠ index in atTop, ∀ point ∈ Metric.ball base radius, 0 < point 0 →
      -data.laplacian (sequence index) (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) =
        data.regularizedLaplacianSource (fun other => sequence index other + scales index * lift other)
          drift (fun other => scales index * regularizer other) (fun other => scales index * forcing other)
          (shearParametrization center (BoundaryShear.boundaryCoefficient 0
            (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) +
        scales index * data.laplacian lift (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hneumann : ∀ᶠ index in atTop, ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ Metric.ball base radius →
        mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = 0) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let parametrization := shearParametrization center coefficient
    let scalar := limit ∘ parametrization
    let source := liftedShearedSource center data coefficient limit drift regularizer forcing lift limitScale
    ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ Metric.ball base radius →
      IntegrableOn (coordinateWeakResidual
        (fun point row column => weightedInverseMetric metric point column row)
        (fun direction => partialD direction scalar) source test) (upperHalfSpace (0 : SpatialIndex)) volume ∧
      (∫ point in upperHalfSpace (0 : SpatialIndex), coordinateWeakResidual
        (fun point row column => weightedInverseMetric metric point column row)
        (fun direction => partialD direction scalar) source test point) = 0 := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let parametrization := shearParametrization center coefficient
  let compact := Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}
  let scalarSequence := fun index => sequence index ∘ parametrization
  let scalar := limit ∘ parametrization
  let weight := fun point => Real.sqrt (metric point).det * drift (parametrization point)
  let zeta := regularizer ∘ parametrization
  let beta := fun point => Real.sqrt (metric point).det *
    (forcing (parametrization point) + data.laplacian lift (parametrization point))
  let liftCoordinate := lift ∘ parametrization
  let representedSequence := fun index => RegularizedNorm.shiftedWeightedCoordinateSourceWithin compact
    (fun point => (metric point)⁻¹) weight zeta beta liftCoordinate (scalarSequence index) (scales index)
  let representedSource := RegularizedNorm.shiftedWeightedCoordinateSourceWithin compact
    (fun point => (metric point)⁻¹) weight zeta beta liftCoordinate scalar limitScale
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  have hupper : compact ⊆ range (𝓡∂ 3) := by
    intro point hpoint
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hunique : UniqueDiffOn ℝ compact := by
    have hbaseRange : base ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hbase.ge
    simpa only [compact, range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  have hregular (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ ∞ coefficient point :=
    (hcoefficient point (hpatch hpoint)).contDiffAt (change.open_source.mem_nhds (hpatch hpoint))
  have htarget (point : SpatialPoint) (hpoint : point ∈ compact) :
      BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    exact hmaps ⟨hpatch hpoint, hupper hpoint⟩
  have hmetric : ContinuousOn metric compact := fun point hpoint =>
    (pulledBackBoundaryMetric_contDiffWithinAt center data coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hregular point hpoint) (htarget point hpoint)).continuousWithinAt.mono hupper
  have hpositive (point : SpatialPoint) (hpoint : point ∈ compact) : (metric point).PosDef :=
    pulledBackBoundaryMetric_posDef center data coefficient (htarget point hpoint)
      (BoundaryShear.shearDerivative_injective_of_chart coefficient change hformula hforward hinverse
        (hpatch hpoint) ((hregular point hpoint).differentiableAt (by simp)))
  have hinverseMetric := tensorInverse_continuousOn hmetric
    (fun point hpoint => (hpositive point hpoint).det_pos.ne')
  have hparametrization : ContinuousOn parametrization compact := fun point hpoint =>
    (shearParametrization_continuousWithinAt center coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hregular point hpoint) (htarget point hpoint)).mono hupper
  have hdensity : ContinuousOn (fun point => Real.sqrt (metric point).det) compact :=
    (((continuous_id : Continuous (fun value : CovariantTensor => value)).matrix_det).comp_continuousOn hmetric).sqrt
  have hweight : ContinuousOn weight compact := hdensity.mul (hdrift.comp_continuousOn hparametrization)
  have hzeta : ContinuousOn zeta compact := hregularizer.comp_continuousOn hparametrization
  have hbeta : ContinuousOn beta compact := hdensity.mul
    ((hforcing.comp_continuousOn hparametrization).add
      (((show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) from
        fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))).continuous).comp_continuousOn hparametrization))
  have hliftCoordinate : ContDiffOn ℝ 1 liftCoordinate compact := by
    intro point hpoint
    exact ((shearScalar_contDiffWithinAt_two center coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) lift (hregular point hpoint) (htarget point hpoint)
      ((hlift.contMDiffAt (x := parametrization point)).of_le (by simp))).of_le (by norm_num)).mono hupper
  have hscalarSequence : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (scalarSequence index) compact := by
    filter_upwards [hsequence] with index hindex
    intro point hpoint
    exact ((shearScalar_contDiffWithinAt_two center coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (sequence index) (hregular point hpoint)
      (htarget point hpoint) (hindex point hpoint)).of_le (by norm_num)).mono hupper
  have hrepresentedSequence : ∀ᶠ index in atTop, ContinuousOn (representedSequence index) compact := by
    filter_upwards [hscalarSequence] with index hindex
    have hshifted : ContDiffOn ℝ 1
        (fun point => scalarSequence index point + scales index * liftCoordinate point) compact :=
      hindex.add (contDiffOn_const.mul hliftCoordinate)
    have hgradient := (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hshifted.continuousOn_fderivWithin hunique le_rfl)
    have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact (hweight.mul ((((hmatrix.comp_continuousOn hinverseMetric).clm_apply hgradient).inner hgradient).add
      ((continuousOn_const.mul hzeta).pow 2)).sqrt).add (continuousOn_const.mul hbeta)
  have hshiftedLimit : ContDiffOn ℝ 1
      (fun point => scalar point + limitScale * liftCoordinate point) compact :=
    hlimit.add (contDiffOn_const.mul hliftCoordinate)
  have hgradientLimit := (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    (hshiftedLimit.continuousOn_fderivWithin hunique le_rfl)
  have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hrepresentedSource : ContinuousOn representedSource compact :=
    (hweight.mul ((((hmatrix.comp_continuousOn hinverseMetric).clm_apply hgradientLimit).inner hgradientLimit).add
      ((continuousOn_const.mul hzeta).pow 2)).sqrt).add (continuousOn_const.mul hbeta)
  have hsourceConvergence : TendstoUniformlyOn representedSequence representedSource atTop compact :=
    RegularizedNorm.shiftedWeightedCoordinateSourceWithin_tendstoUniformlyOn hcompact hunique
      (fun point => (metric point)⁻¹) weight zeta beta liftCoordinate hinverseMetric hweight hzeta hbeta
      hliftCoordinate scalarSequence scalar hscalarSequence hlimit scales limitScale hscales hderivatives
  have hneighborhood (point : SpatialPoint) (hpoint : point ∈ Metric.ball base radius ∩ upperHalfSpace (0 : SpatialIndex)) :
      compact ∈ 𝓝 point := by
    have hopen : IsOpen (Metric.ball base radius ∩ upperHalfSpace (0 : SpatialIndex)) :=
      Metric.isOpen_ball.inter
        (isOpen_lt (f := fun _ : SpatialPoint => (0 : ℝ))
          (g := fun other : SpatialPoint => other (0 : SpatialIndex)) continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
    apply Filter.mem_of_superset (hopen.mem_nhds hpoint)
    intro other hother
    refine ⟨Metric.ball_subset_closedBall hother.1, ?_⟩
    change 0 ≤ other (0 : SpatialIndex)
    exact (show 0 < other (0 : SpatialIndex) from hother.2).le
  have hsourceEquality : ∀ᶠ index in atTop, ∀ point ∈
      Metric.ball base radius ∩ upperHalfSpace (0 : SpatialIndex),
      representedSequence index point =
        liftedShearedSource center data coefficient (sequence index) drift regularizer forcing lift (scales index) point := by
    filter_upwards [hsequence] with index hindex
    intro point hpoint
    have hpointCompact : point ∈ compact := by
      change point ∈ Metric.closedBall base radius ∧ 0 ≤ point (0 : SpatialIndex)
      exact ⟨Metric.ball_subset_closedBall hpoint.1,
        (show 0 < point (0 : SpatialIndex) from hpoint.2).le⟩
    symm
    exact liftedShearedSource_eq_shiftedWeightedCoordinateSourceWithin center data coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) change hformula hforward hinverse
      (hneighborhood point hpoint) (hpatch hpointCompact) hpoint.2
      ((hregular point hpointCompact).differentiableAt (by simp))
      (by rw [hformula]; exact htarget point hpointCompact)
      (sequence index) drift regularizer forcing lift (scales index)
      ((hindex point hpointCompact).mdifferentiableAt (by norm_num))
      (hlift.mdifferentiableAt (by simp))
  have hlimitEquality (point : SpatialPoint)
      (hpoint : point ∈ Metric.ball base radius ∩ upperHalfSpace (0 : SpatialIndex)) :
      representedSource point =
        liftedShearedSource center data coefficient limit drift regularizer forcing lift limitScale point := by
    have hpointCompact : point ∈ compact := by
      change point ∈ Metric.closedBall base radius ∧ 0 ≤ point (0 : SpatialIndex)
      exact ⟨Metric.ball_subset_closedBall hpoint.1,
        (show 0 < point (0 : SpatialIndex) from hpoint.2).le⟩
    symm
    exact liftedShearedSource_eq_shiftedWeightedCoordinateSourceWithin center data coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) change hformula hforward hinverse
      (hneighborhood point hpoint) (hpatch hpointCompact) hpoint.2
      ((hregular point hpointCompact).differentiableAt (by simp))
      (by rw [hformula]; exact htarget point hpointCompact)
      limit drift regularizer forcing lift limitScale
      (hlimitIntrinsic.mdifferentiableAt one_ne_zero) (hlift.mdifferentiableAt (by simp))
  have hprincipal (row column : SpatialIndex) : ContinuousOn
      (fun point => weightedInverseMetric metric point column row) compact := by
    change ContinuousOn (fun point => Real.sqrt (metric point).det *
      (metric point)⁻¹ column row) compact
    have hentry : ContinuousOn (fun point => (metric point)⁻¹ column row) compact := by
      change ContinuousOn ((tensorEntryMap column row) ∘ (fun point => (metric point)⁻¹)) compact
      exact (tensorEntryMap column row).continuous.comp_continuousOn hinverseMetric
    exact hdensity.mul hentry
  apply halfSpace_weak_residual_limit 0 base radius
    (fun point row column => weightedInverseMetric metric point column row) hprincipal
    scalarSequence scalar
    (fun index => liftedShearedSource center data coefficient (sequence index)
      drift regularizer forcing lift (scales index))
    (liftedShearedSource center data coefficient limit drift regularizer forcing lift limitScale)
    representedSequence representedSource hscalarSequence hlimit hunique hderivatives
    hrepresentedSequence hrepresentedSource hsourceConvergence hsourceEquality hlimitEquality
  filter_upwards [hsequence, hequation, hneumann] with index hindex hequationIndex hneumannIndex
  intro test htest hsupport hsupportBall
  exact (integral_lifted_sheared_scalar_equation_test center data change hformula hforward hinverse
    hcoefficient hmaps (sequence index) drift regularizer forcing lift (scales index) test
    (htest.of_le (by simp)) hsupport
    (fun point hpoint hnonnegative => hpatch ⟨Metric.ball_subset_closedBall (hsupportBall hpoint), hnonnegative⟩)
    (fun point hpoint hnonnegative => hindex point
      ⟨Metric.ball_subset_closedBall (hsupportBall hpoint), hnonnegative⟩)
    (fun point hpoint hpositive => hequationIndex point (hsupportBall hpoint) hpositive)
    (fun point hchart htestPoint => hneumannIndex point hchart (hsupportBall htestPoint))).2

end BoundaryPoint

end

end JSPPenrose
