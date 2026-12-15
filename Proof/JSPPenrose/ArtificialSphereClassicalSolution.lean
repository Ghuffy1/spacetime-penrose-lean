module

public import JSPPenrose.ArtificialSphereSemilinearWeakSolution
public import JSPPenrose.ArtificialDirichletSemilinearH4
public import JSPPenrose.ArtificialSphereClassicalEquation

/-!
One actual sphere chart, localized graph and reflected operator produce
the weak equation, upper H4, C2 zero-face representative and pointwise
classical equation together. The equation and source witnesses are
retained for transfer to an intrinsic scalar representative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance sphereClassicalMeasurableSpace : MeasurableSpace M := borel M
local instance sphereClassicalBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_sphere_semilinear_classical_data
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius)
    (hcompact : IsCompact (closure (interior ((endChart.outerTail radius)ᶜ))))
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0) :
    let domain := interior ((endChart.outerTail radius)ᶜ)
    ∃ chart : SmoothCoordinateChart M, ∃ outerRadius : ℝ,
      0 < outerRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source, point ∈ domain ↔ 0 < chart.chart point 0) ∧
      ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
          H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0),
        (∀ value, localGraph value ∈ H01 (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)) ∧
        (∀ value, (localGraph value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict
          (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 4))]
            (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm) ∧
        ∃ operator : FullEllipticOp 3,
          Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
          (∀ point ∈ ball (0 : SpatialPoint) outerRadius,
            operator.a point = reflectedMatrix 0
              (transposedWeightedInverseMetric (chart.metricInCoordinates data)) point) ∧
          operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
      ∀ function : IntrinsicH1 data domain hcompact,
        (∀ test : IntrinsicH1 data domain hcompact,
          IntrinsicH1.dirichletForm data hcompact function test =
            inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
              hdrift.continuous hregularizer.continuous hforcing.continuous hlift function)
              (IntrinsicH1.valueMap data hcompact test)) →
        ∃ extension : H1amb (ball (0 : SpatialPoint) (outerRadius / 4)),
          ∃ extendedSource : L2D (ball (0 : SpatialPoint) (outerRadius / 4)),
            IsLocalWeakSolution operator (ball (0 : SpatialPoint) (outerRadius / 4))
              extension extendedSource ∧
            ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict
              (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 4))]
                (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm) ∧
            ((extendedSource : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (ball (0 : SpatialPoint) (outerRadius / 4))]
                signedExtension 0 (-1) (fun point => chart.volumeDensity data point *
                  (drift (chart.chart.symm point) * RegularizedNorm.metricValue
                    (coordinatePrincipal (chart.metricInCoordinates data) point)
                    (WithLp.toLp 2 (fun direction => extension direction.succ point) +
                      gradient (lift ∘ chart.chart.symm) point)
                    (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point)))) ∧
        ∃ upperValue : L2D (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 40)),
          Nonempty (HasIteratedWeakDerivOn
            (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 40)) 4 upperValue) ∧
          ∃ representative : SpatialPoint → ℝ,
            ContinuousOn representative (ball (0 : SpatialPoint) (outerRadius / 40)) ∧
            ((representative : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 40))]
                (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm) ∧
            ((upperValue : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 40))]
                representative) ∧
            ContDiffOn ℝ 2 representative
              (closedBall (0 : SpatialPoint) (outerRadius / 80) ∩ closedUpperHalfSpace 0) ∧
            (∀ point ∈ ball (0 : SpatialPoint) (outerRadius / 80) ∩ closedUpperHalfSpace 0,
              ContDiffWithinAt ℝ 2 representative (closedUpperHalfSpace 0) point) ∧
            (∀ point ∈ closedBall (0 : SpatialPoint) (outerRadius / 80),
              point 0 = 0 → representative point = 0) ∧
            ((representative : SpatialPoint → ℝ) =ᵐ[volume.restrict
              (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 40))]
                (extension 0 : SpatialPoint → ℝ)) ∧
            (∀ direction, (extension direction.succ : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80))]
                partialD direction representative) ∧
            ∀ point ∈ openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80),
              -coordinateLaplacian (chart.metricInCoordinates data) representative point =
                drift (chart.chart.symm point) * RegularizedNorm.metricValue
                  (coordinatePrincipal (chart.metricInCoordinates data) point)
                  (gradient representative point + gradient (lift ∘ chart.chart.symm) point)
                  (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) := by
  dsimp only
  obtain ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget,
      hchartSource, hside, hmixed, cutoff, hcutoff, hsupport, hsource,
      hcoordinateSupport, hone, inverse, hinverse, hinverseEq, measureBound, hmeasureBound,
      hdomination, localGraph, hgenerators, hgraph, hvalue, matrixExtension, operator,
      ⟨hoperator⟩, hprincipal, htransport, hzeroth, hmatrixExtension, hlocalPrincipal,
      hcoefficients, hsolutionData⟩ :=
    exists_sphere_semilinear_weak_solution_data data endChart radius hlarge center hcenter hcompact
      drift regularizer forcing lift hdrift.continuous hregularizer.continuous hforcing.continuous hlift
  let metric := chart.metricInCoordinates data
  let matrix := transposedWeightedInverseMetric metric
  let coefficient : TensorField := fun point => (metric point)⁻¹
  let weight := fun point => chart.volumeDensity data point * drift (chart.chart.symm point)
  let coordinateRegularizer := regularizer ∘ chart.chart.symm
  let coordinateForcing := fun point => chart.volumeDensity data point * forcing (chart.chart.symm point)
  let shift := gradient (lift ∘ chart.chart.symm)
  have hclosedTarget {smaller : ℝ} (hsmaller : smaller ≤ outerRadius)
      {point : SpatialPoint} (hpoint : point ∈ closedBall (0 : SpatialPoint) smaller) :
      point ∈ chart.chart.target := htarget (closedBall_subset_closedBall hsmaller hpoint)
  have hsourceTarget {point : SpatialPoint}
      (hpoint : point ∈ closedBall (0 : SpatialPoint) (outerRadius / 8) ∩ closedUpperHalfSpace 0) :
      point ∈ chart.chart.target := hclosedTarget (by linarith) hpoint.1
  have hcoefficient : ∀ point ∈ closedBall (0 : SpatialPoint) (outerRadius / 8) ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 coefficient (closedUpperHalfSpace 0) point := by
    intro point hpoint
    exact ((contDiffAt_tensor_inverse
      (chart.metricInCoordinates_contDiffAt data (hsourceTarget hpoint))
      (chart.metricInCoordinates_posDef data (hsourceTarget hpoint)).det_pos.ne').of_le
        (by simp)).contDiffWithinAt
  have hweight : ∀ point ∈ closedBall (0 : SpatialPoint) (outerRadius / 8) ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 weight (closedUpperHalfSpace 0) point := by
    intro point hpoint
    exact (((chart.volumeDensity_contDiffAt data (hsourceTarget hpoint)).mul
      (chart.scalar_contDiffAt drift hdrift (hsourceTarget hpoint))).of_le (by simp)).contDiffWithinAt
  have hcoordinateRegularizer : ∀ point ∈
      closedBall (0 : SpatialPoint) (outerRadius / 8) ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 coordinateRegularizer (closedUpperHalfSpace 0) point := by
    intro point hpoint
    exact ((chart.scalar_contDiffAt regularizer hregularizer (hsourceTarget hpoint)).of_le
      (by simp)).contDiffWithinAt
  have hcoordinateForcing : ∀ point ∈
      closedBall (0 : SpatialPoint) (outerRadius / 8) ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 coordinateForcing (closedUpperHalfSpace 0) point := by
    intro point hpoint
    exact (((chart.volumeDensity_contDiffAt data (hsourceTarget hpoint)).mul
      (chart.scalar_contDiffAt forcing hforcing (hsourceTarget hpoint))).of_le (by simp)).contDiffWithinAt
  have hshift : ∀ point ∈ closedBall (0 : SpatialPoint) (outerRadius / 8) ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 shift (closedUpperHalfSpace 0) point := by
    intro point hpoint
    have hscalar := chart.scalar_contDiffAt lift hlift (hsourceTarget hpoint)
    change ContDiffWithinAt ℝ 2
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
        (fderiv ℝ (lift ∘ chart.chart.symm) other)) (closedUpperHalfSpace 0) point
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      point (hscalar.fderiv_right (m := 2) (by simp))).contDiffWithinAt
  have hregular : ∀ row column, ∀ point ∈
      closedBall (0 : SpatialPoint) (outerRadius / 24) ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 3 (fun other => matrix other row column) (closedUpperHalfSpace 0) point := by
    intro row column point hpoint
    have hp := hclosedTarget (by linarith : outerRadius / 24 ≤ outerRadius) hpoint.1
    have hweighted := weightedInverseMetric_contDiffAt
      (chart.metricInCoordinates_contDiffAt data hp) (chart.metricInCoordinates_posDef data hp).det_pos
    exact (((tensorEntryMap column row).contDiff.contDiffAt.comp point hweighted).of_le
      (by simp)).contDiffWithinAt
  have hmixedMatrix : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ ball (0 : SpatialPoint) (outerRadius / 4), point 0 = 0 → matrix point row column = 0 := by
    intro row column hparity point hpoint hface
    have hzero := hmixed point (hclosedTarget (by linarith : outerRadius / 4 ≤ outerRadius)
      (ball_subset_closedBall hpoint)) hface
    change Real.sqrt (metric point).det * (metric point)⁻¹ column row = 0
    by_cases hrow : row = 0
    · have hcolumn : column ≠ 0 := by
        intro hcolumn
        exact hparity (iff_of_true hrow hcolumn)
      subst row
      rw [hzero.1 column hcolumn, mul_zero]
    · have hcolumn : column = 0 := by
        by_contra hcolumn
        exact hparity (iff_of_false hrow hcolumn)
      subst column
      rw [hzero.2 row hrow, mul_zero]
  obtain ⟨thirdCoefficients⟩ := hcoefficients (outerRadius / 16) (outerRadius / 12)
    (by linarith) (by linarith) (by linarith)
  have hpositiveMatrix : ∀ point ∈
      closedBall (0 : SpatialPoint) (outerRadius / 40) ∩ closedUpperHalfSpace 0,
      thirdCoefficients.ellipticity ≤ matrix point 0 0 := by
    intro point hpoint
    have h := thirdCoefficients.diagonal_positive point
      ⟨closedBall_subset_closedBall (by linarith : outerRadius / 40 ≤ outerRadius / 16) hpoint.1, hpoint.2⟩
    have hentry : operator.a point 0 0 = matrix point 0 0 := by
      rw [hlocalPrincipal point (closedBall_subset_ball (by linarith : outerRadius / 40 < outerRadius) hpoint.1)]
      exact signedExtension_of_nonneg 0 _ _ hpoint.2
    rwa [hentry] at h
  refine ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget, hchartSource, hside,
    localGraph, hgraph, hvalue, operator, ⟨hoperator⟩, hlocalPrincipal, htransport, hzeroth, ?_⟩
  intro function hequation
  obtain ⟨localSource, hsourceFormula, extension, extendedSource, hsolution,
      hextensionValue, hextensionGradient, hextensionSource⟩ := hsolutionData function hequation
  let innerRegion := ball (0 : SpatialPoint) (outerRadius / 4) ∩ upperHalfSpace (0 : SpatialIndex)
  let hinner : MeasurableSet innerRegion :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  let houter : MeasurableSet (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace (0 : SpatialIndex)) :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  let restricted := restrictHalfBallGraph 0 outerRadius (outerRadius / 4) (localGraph function)
  have hinnerOuter : innerRegion ⊆ ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0 :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hrestricted (index : Fin 4) : (restricted index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict innerRegion] (localGraph function index : SpatialPoint → ℝ) :=
    coeFn_restrictL2_extendL2_of_subset houter hinner hinnerOuter (localGraph function index)
  have hextensionUpper : (extension 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict innerRegion] (localGraph function 0 : SpatialPoint → ℝ) := by
    have hfirst : (extension 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict innerRegion] oddScalar 0 (extendL2 hinner (restricted 0)) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hextensionValue
    have hsecond : oddScalar 0 (extendL2 hinner (restricted 0))
        =ᵐ[volume.restrict innerRegion] (restricted 0 : SpatialPoint → ℝ) :=
      oddScalar_zeroExtension_ae_on_upper hinner 0 (fun _ hpoint => hpoint.2) (restricted 0)
    exact Filter.EventuallyEq.trans hfirst (Filter.EventuallyEq.trans hsecond (hrestricted 0))
  have hextensionPartial (direction : SpatialIndex) : (extension direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict innerRegion] (localGraph function direction.succ : SpatialPoint → ℝ) := by
    have hfirst : (extension direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict innerRegion]
          oddGradient 0 (fun index => extendL2 hinner (restricted index.succ)) direction :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hextensionGradient direction)
    have hsecond : oddGradient 0 (fun index => extendL2 hinner (restricted index.succ)) direction
        =ᵐ[volume.restrict innerRegion] (restricted direction.succ : SpatialPoint → ℝ) :=
      oddGradient_zeroExtension_ae_on_upper hinner 0 (fun _ hpoint => hpoint.2) restricted direction
    exact Filter.EventuallyEq.trans hfirst
      (Filter.EventuallyEq.trans hsecond (hrestricted direction.succ))
  have hsourceUpper : (extendL2 hinner localSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict innerRegion] (localSource : SpatialPoint → ℝ) := by
    filter_upwards [ae_restrict_of_ae (coeFn_extendL2 hinner localSource), ae_restrict_mem hinner]
      with point hpoint hmember
    rw [hpoint, indicator_of_mem hmember]
  have hnormalizedSource : (extendL2 hinner localSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict innerRegion] fun point => weight point *
        RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
          (WithLp.toLp 2 (fun direction => extension direction.succ point) + shift point)
          (coordinateRegularizer point) + coordinateForcing point := by
    filter_upwards [hsourceUpper.trans hsourceFormula, ae_all_iff.mpr hextensionPartial]
      with point hsourcePoint hgradientPoint
    have hvector : WithLp.toLp 2 (fun direction : SpatialIndex => localGraph function direction.succ point) =
        WithLp.toLp 2 (fun direction : SpatialIndex => extension direction.succ point) := by
      ext direction
      exact (hgradientPoint direction).symm
    dsimp only [coordinatePrincipal, coefficient, metric, coordinateRegularizer,
      coordinateForcing, weight, shift, Function.comp_apply] at hsourcePoint ⊢
    rw [hsourcePoint, hvector]
    ring
  have hactualSource : (extendedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) (outerRadius / 4))]
        signedExtension 0 (-1) (fun point => weight point *
          RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
            (WithLp.toLp 2 (fun direction => extension direction.succ point) + shift point)
            (coordinateRegularizer point) + coordinateForcing point) :=
    hextensionSource.trans (signedExtension_congr_on_upper_halfBall 0 (-1) (outerRadius / 4) hnormalizedSource)
  obtain ⟨upperValue, ⟨hfour⟩, hupperValue⟩ :=
    exists_upper_H4_of_odd_semilinear_solution
      (radius := outerRadius / 40) (middleRadius := outerRadius / 32)
      (h2Radius := outerRadius / 24) (sourceRadius := outerRadius / 20)
      (h3Radius := outerRadius / 16) (h3MiddleRadius := outerRadius / 12)
      (sourceH1Radius := outerRadius / 8) (outerRadius := outerRadius / 4)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
      matrix coefficient operator hoperator
      (fun point hp => hlocalPrincipal point (ball_subset_ball (by linarith) hp))
      htransport hzeroth hregular hmixedMatrix thirdCoefficients.ellipticity
      thirdCoefficients.ellipticity_pos hpositiveMatrix thirdCoefficients
      weight coordinateRegularizer coordinateForcing shift hcoefficient hweight
      hcoordinateRegularizer hcoordinateForcing hshift
      (fun point hp => coordinatePrincipal_symmetric (chart.metricInCoordinates_posDef data (hsourceTarget hp)))
      (fun point hp vector hv => coordinatePrincipal_positive
        (chart.metricInCoordinates_posDef data (hsourceTarget hp)) vector hv)
      (fun point _ => hregularizerNonzero (chart.chart.symm point))
      extension extendedSource hsolution hactualSource
  obtain ⟨representative, hcontinuous, hrepresentative, hC2, hC2Within, hzero⟩ :=
    exists_C2_zero_representative_of_odd_solution_and_upper_H4 0
      (radius := outerRadius / 80) (regularityRadius := outerRadius / 40)
      (outerRadius := outerRadius / 4) (by linarith) (by linarith) (by linarith)
      operator hoperator extension extendedSource hsolution
      (extendL2 hinner (restricted 0)) hextensionValue upperValue hfour hupperValue
  have hrepresentativeUpper : representative
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 40))]
        (extension 0 : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hrepresentative
  have hvalueInner : (extension 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict innerRegion]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm :=
    hextensionUpper.trans (hvalue function)
  have hnormalizedSourceDensity : (extendedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) (outerRadius / 4))]
        signedExtension 0 (-1) (fun point => chart.volumeDensity data point *
          (drift (chart.chart.symm point) * RegularizedNorm.metricValue
            (coordinatePrincipal (chart.metricInCoordinates data) point)
            (WithLp.toLp 2 (fun direction => extension direction.succ point) +
              gradient (lift ∘ chart.chart.symm) point)
            (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point))) := by
    apply hextensionSource.trans
    apply signedExtension_congr_on_upper_halfBall 0 (-1) (outerRadius / 4)
    filter_upwards [hnormalizedSource] with point hpoint
    rw [hpoint]
    dsimp only [weight, coordinateForcing, coordinateRegularizer, shift, coefficient, coordinatePrincipal,
      metric, Function.comp_apply]
    ring
  have hC2Open : ContDiffOn ℝ 2 representative
      (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80)) :=
    hC2.mono (fun point hp => ⟨ball_subset_closedBall hp.1,
      show point ∈ closedUpperHalfSpace 0 from
        (show (0 : ℝ) < point 0 from hp.2).le⟩)
  have hsmallRadius : outerRadius / 80 ≤ outerRadius / 40 := by linarith only [houterRadius]
  have hrepresentativeSmall : representative
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80))]
        (extension 0 : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ (ball_subset_ball hsmallRadius)) hrepresentativeUpper
  have hvalueClassical : (extension 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80))] representative :=
    Filter.EventuallyEq.symm hrepresentativeSmall
  obtain ⟨hgradientClassical, hequationClassical⟩ :=
    coordinate_equation_of_actual_odd_semilinear_solution data chart (by linarith)
      (fun point hp => htarget (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hp.1)))
      operator (fun point hp => hlocalPrincipal point (ball_subset_ball (by linarith) hp))
      htransport hzeroth drift regularizer forcing lift hdrift.continuous hregularizer.continuous
      hforcing.continuous hlift extension extendedSource hsolution hnormalizedSourceDensity
      representative hC2Open hvalueClassical
  exact ⟨extension, extendedSource, hsolution, hvalueInner, hnormalizedSourceDensity,
    upperValue, ⟨hfour⟩, representative, hcontinuous,
    hrepresentativeUpper.trans (ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ (ball_subset_ball (by linarith))) hvalueInner),
    hupperValue.trans hrepresentativeUpper.symm, hC2, hC2Within, hzero,
    hrepresentativeUpper, hgradientClassical, hequationClassical⟩

theorem exists_sphere_lifted_classical_data
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius)
    (hcompact : IsCompact (closure (interior ((endChart.outerTail radius)ᶜ))))
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0) :
    let totalForcing := fun point => forcing point + data.laplacian lift point
    let htotalForcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ totalForcing :=
      hforcing.add (fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point)))
    let domain := interior ((endChart.outerTail radius)ᶜ)
    ∃ chart : SmoothCoordinateChart M, ∃ outerRadius : ℝ,
      0 < outerRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source, point ∈ domain ↔ 0 < chart.chart point 0) ∧
      ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
          H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0),
        (∀ value, localGraph value ∈ H01 (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)) ∧
        (∀ value, (localGraph value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict
          (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 4))]
            (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm) ∧
        ∃ operator : FullEllipticOp 3,
          Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
          (∀ point ∈ ball (0 : SpatialPoint) outerRadius,
            operator.a point = reflectedMatrix 0
              (transposedWeightedInverseMetric (chart.metricInCoordinates data)) point) ∧
          operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
      ∀ function : IntrinsicH1 data domain hcompact,
        (∀ test : IntrinsicH1 data domain hcompact,
          IntrinsicH1.dirichletForm data hcompact function test =
            inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer totalForcing lift
              hdrift.continuous hregularizer.continuous htotalForcing.continuous hlift function)
              (IntrinsicH1.valueMap data hcompact test)) →
        ∃ extension : H1amb (ball (0 : SpatialPoint) (outerRadius / 4)),
          ∃ extendedSource : L2D (ball (0 : SpatialPoint) (outerRadius / 4)),
            IsLocalWeakSolution operator (ball (0 : SpatialPoint) (outerRadius / 4))
              extension extendedSource ∧
            ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict
              (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 4))]
                (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm) ∧
            ((extendedSource : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (ball (0 : SpatialPoint) (outerRadius / 4))]
                signedExtension 0 (-1) (fun point => chart.volumeDensity data point *
                  (drift (chart.chart.symm point) * RegularizedNorm.metricValue
                    (coordinatePrincipal (chart.metricInCoordinates data) point)
                    (WithLp.toLp 2 (fun direction => extension direction.succ point) +
                      gradient (lift ∘ chart.chart.symm) point)
                    (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) +
                      data.laplacian lift (chart.chart.symm point)))) ∧
        ∃ representative : SpatialPoint → ℝ,
          ContinuousOn representative (ball (0 : SpatialPoint) (outerRadius / 40)) ∧
          (representative =ᵐ[volume.restrict
            (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 40))]
              (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm) ∧
          (representative =ᵐ[volume.restrict
            (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 40))]
              (extension 0 : SpatialPoint → ℝ)) ∧
          ContDiffOn ℝ 2 representative
            (closedBall (0 : SpatialPoint) (outerRadius / 80) ∩ closedUpperHalfSpace 0) ∧
          (∀ point ∈ closedBall (0 : SpatialPoint) (outerRadius / 80),
            point 0 = 0 → representative point = 0) ∧
          (∀ point ∈ openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80),
            ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (representative ∘ chart.chart) (chart.chart.symm point) ∧
            ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2
              (fun other => representative (chart.chart other) + lift other) (chart.chart.symm point) ∧
            -data.laplacian (fun other => representative (chart.chart other) + lift other)
                (chart.chart.symm point) =
              data.regularizedLaplacianSource (fun other => representative (chart.chart other) + lift other)
                drift regularizer forcing (chart.chart.symm point)) ∧
          (∀ point ∈ closedBall (0 : SpatialPoint) (outerRadius / 80), point 0 = 0 →
            representative point + lift (chart.chart.symm point) = lift (chart.chart.symm point)) ∧
          ∀ scalar : M → ℝ,
            (scalar ∘ chart.chart.symm =ᵐ[volume.restrict
              (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80))]
                (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm) →
            ContDiffOn ℝ 2 (scalar ∘ chart.chart.symm)
              (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80)) →
            ∀ point ∈ openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80),
              ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 scalar (chart.chart.symm point) ∧
              ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (fun other => scalar other + lift other) (chart.chart.symm point) ∧
              -data.laplacian (fun other => scalar other + lift other) (chart.chart.symm point) =
                data.regularizedLaplacianSource (fun other => scalar other + lift other)
                  drift regularizer forcing (chart.chart.symm point) := by
  dsimp only
  let totalForcing := fun point => forcing point + data.laplacian lift point
  have htotalForcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ totalForcing :=
    hforcing.add (fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point)))
  obtain ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget,
      hchartSource, hside, localGraph, hgraph, hgraphValue, operator, hoperator,
      hprincipal, htransport, hzeroth, hregularity⟩ :=
    exists_sphere_semilinear_classical_data data endChart radius hlarge center hcenter hcompact
      drift regularizer totalForcing lift hdrift hregularizer htotalForcing hlift hregularizerNonzero
  refine ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget,
    hchartSource, hside, localGraph, hgraph, hgraphValue, operator, hoperator,
    hprincipal, htransport, hzeroth, ?_⟩
  intro function hequation
  obtain ⟨extension, extendedSource, hsolution, hextensionValue, hsourceFormula,
      _upperValue, _hfour, representative, hcontinuous, hvalue, _hupperValue,
      hC2, _hC2Within, hzero, hrepresentative, _hgradient, hequationCoordinate⟩ :=
    hregularity function hequation
  have hsourceFormulaExpanded : (extendedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) (outerRadius / 4))]
        signedExtension 0 (-1) (fun point => chart.volumeDensity data point *
          (drift (chart.chart.symm point) * RegularizedNorm.metricValue
            (coordinatePrincipal (chart.metricInCoordinates data) point)
            (WithLp.toLp 2 (fun direction => extension direction.succ point) +
              gradient (lift ∘ chart.chart.symm) point)
            (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) +
              data.laplacian lift (chart.chart.symm point))) := by
    simpa only [totalForcing, add_assoc] using hsourceFormula
  have hsmallTarget : openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80) ⊆ chart.chart.target :=
    fun _ hp => htarget (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hp.1))
  have hC2Open : ContDiffOn ℝ 2 representative
      (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80)) :=
    hC2.mono (fun point hp => ⟨ball_subset_closedBall hp.1,
      show point ∈ closedUpperHalfSpace 0 from
        (show (0 : ℝ) < point 0 from hp.2).le⟩)
  have hlocalEquation := intrinsic_total_equation_of_coordinate_correction data chart
    (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80)) (isOpen_openUpperHalfBall 0 0 _)
    hsmallTarget representative hC2Open drift regularizer forcing lift hlift
    (fun point hp => by simpa only [totalForcing, add_assoc] using hequationCoordinate point hp)
  refine ⟨extension, extendedSource, hsolution, hextensionValue, hsourceFormulaExpanded,
    representative, hcontinuous, hvalue, hrepresentative, hC2, hzero, hlocalEquation, ?_, ?_⟩
  · intro point hpoint hface
    rw [hzero point hpoint hface, zero_add]
  · intro scalar hscalar hscalarC2
    apply intrinsic_total_equation_of_matching_representative data chart (by linarith)
      hsmallTarget operator
      (fun point hp => hprincipal point (ball_subset_ball (by linarith) hp))
      htransport hzeroth drift regularizer forcing lift scalar hdrift.continuous hregularizer.continuous
      hforcing hlift extension extendedSource hsolution hsourceFormulaExpanded
      ((IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
      (ae_restrict_of_ae_restrict_of_subset
        (inter_subset_inter_left _ (ball_subset_ball (by linarith))) hextensionValue)
      hscalar hscalarC2


end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
