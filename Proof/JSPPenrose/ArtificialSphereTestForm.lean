module

public import JSPPenrose.ArtificialSphereH01
public import JSPPenrose.IntrinsicLocalSourceIdentity
public import JSPPenrose.CoordinateTestPairing
public import EllipticPdes.Extension.Basic

/-!
The intrinsic Dirichlet form is identified with the actual outer H01
coordinate graph on a smaller half-ball where its cutoff equals one.
The proof extends the exact smooth-generator identity by continuity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance sphereTestFormMeasurableSpace : MeasurableSpace M := borel M
local instance sphereTestFormBorelSpace : BorelSpace M := ⟨rfl⟩

def restrictGraph (larger smaller : Set SpatialPoint) (hlarger : MeasurableSet larger) :
    H1amb larger →L[ℝ] H1amb smaller :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => L2D smaller)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun index =>
      (restrictL2 (Ω := smaller)).comp
        ((extendL2 hlarger).toContinuousLinearMap.comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D larger) index)))

theorem restrictGraph_ae {larger smaller : Set SpatialPoint}
    (hlarger : MeasurableSet larger) (hsmaller : MeasurableSet smaller)
    (hsubset : smaller ⊆ larger) (graph : H1amb larger) (index : Fin 4) :
    (restrictGraph larger smaller hlarger graph index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict smaller] (graph index : SpatialPoint → ℝ) :=
  coeFn_restrictL2_extendL2_of_subset hlarger hsmaller hsubset (graph index)

theorem dirichletForm_inner_coordinateTest
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (outerRadius radius : ℝ) (hradii : radius ≤ outerRadius)
    (htarget : closedBall (0 : SpatialPoint) outerRadius ⊆ chart.chart.target)
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : HasCompactSupport cutoff) (hsource : tsupport cutoff ⊆ chart.chart.source)
    (hone : ∀ point ∈ ball (0 : SpatialPoint) radius, cutoff (chart.chart.symm point) = 1)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0))
    (hgenerators : ∀ generator : EnergyGenerator data domain hcompact,
      localGraph generator = restrictAmbientH1
        (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace 0)
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
          (EnergyGenerator.toSmooth data hcompact generator)))
    (test : SpatialPoint → ℝ)
    (htest : IsTestFn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0) test)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain)
    (function : IntrinsicH1 data domain hcompact) :
    IntrinsicH1.dirichletForm data hcompact function
      ((show EnergyGenerator data domain hcompact from
        chart.coordinateTestGenerator test htest.1 htest.2.1
          (htest.2.2.trans (inter_subset_left.trans
            (ball_subset_closedBall.trans ((closedBall_subset_closedBall hradii).trans htarget))))
          hdomain) : IntrinsicH1 data domain hcompact) =
      ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace 0,
        chart.volumeDensity data point *
          inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
            (WithLp.toLp 2 (fun direction : SpatialIndex => localGraph function direction.succ point)))
            (gradient test point) := by
  let outerRegion := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace (0 : SpatialIndex)
  let innerRegion := ball (0 : SpatialPoint) radius ∩ upperHalfSpace (0 : SpatialIndex)
  have houter : MeasurableSet outerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hinner : MeasurableSet innerRegion := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hsubset : innerRegion ⊆ outerRegion := inter_subset_inter_left _ (ball_subset_ball hradii)
  have htargetInner : innerRegion ⊆ chart.chart.target :=
    hsubset.trans (inter_subset_left.trans (ball_subset_closedBall.trans htarget))
  have htestTarget : tsupport test ⊆ chart.chart.target := htest.2.2.trans htargetInner
  let testGenerator : EnergyGenerator data domain hcompact :=
    chart.coordinateTestGenerator test htest.1 htest.2.1 htestTarget hdomain
  let density := chart.volumeDensity data
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  let innerGraph := (restrictGraph outerRegion innerRegion houter).comp localGraph
  let gradientMap := (coordinateGradientMap innerRegion).comp innerGraph
  let testVector := fun point => density point • coefficient point (gradient test point)
  have hcoefficient : ContinuousOn coefficient (closedBall (0 : SpatialPoint) outerRadius) := by
    have hinverse : ContinuousOn (fun point => (chart.metricInCoordinates data point)⁻¹)
        (closedBall (0 : SpatialPoint) outerRadius) := by
      intro point hpoint
      exact (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
        (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
    have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact hmatrix.comp_continuousOn hinverse
  have htestGradient : Continuous (gradient test) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ test point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
      (htest.1.continuous_fderiv (by simp))
  have htestVector : MemLp testVector 2 (volume.restrict innerRegion) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hinner (isCompact_closedBall _ _)
      (hsubset.trans (inter_subset_left.trans ball_subset_closedBall))
      (((chart.volumeDensity_continuousOn data).mono htarget).smul
        (hcoefficient.clm_apply htestGradient.continuousOn)) 2
  let testClass := htestVector.toLp testVector
  let coordinateForm := fun value : IntrinsicH1 data domain hcompact => inner ℝ testClass (gradientMap value)
  have hcontinuous : Continuous coordinateForm := continuous_const.inner gradientMap.continuous
  have hformContinuous : Continuous (fun value : IntrinsicH1 data domain hcompact =>
      IntrinsicH1.dirichletForm data hcompact value testGenerator) := by fun_prop
  have hformula (value : IntrinsicH1 data domain hcompact) :
      coordinateForm value = ∫ point in innerRegion, density point *
        inner ℝ (coefficient point (WithLp.toLp 2
          (fun direction : SpatialIndex => localGraph value direction.succ point))) (gradient test point) := by
    change inner ℝ testClass (gradientMap value) = _
    rw [L2.inner_def]
    have hcomponents : ∀ index : Fin 4,
        (innerGraph value index : SpatialPoint → ℝ) =ᵐ[volume.restrict innerRegion]
          (localGraph value index : SpatialPoint → ℝ) :=
      fun index => restrictGraph_ae houter hinner hsubset (localGraph value) index
    apply integral_congr_ae
    filter_upwards [htestVector.coeFn_toLp,
      coordinateGradientMap_ae innerRegion (innerGraph value), ae_all_iff.mpr hcomponents,
      ae_restrict_mem hinner] with point htestPoint hgradient hcomponent hpoint
    change inner ℝ (testClass point)
      ((coordinateGradientMap innerRegion (innerGraph value) : SpatialPoint → SpatialPoint) point) = _
    rw [htestPoint, hgradient]
    change inner ℝ (density point • coefficient point (gradient test point))
      (WithLp.toLp 2 (fun direction : SpatialIndex => innerGraph value direction.succ point)) = _
    rw [real_inner_smul_left]
    have hvector : (WithLp.toLp 2 (fun direction : SpatialIndex => innerGraph value direction.succ point) :
        SpatialPoint) = WithLp.toLp 2 (fun direction : SpatialIndex => localGraph value direction.succ point) := by
      ext direction
      exact hcomponent direction.succ
    rw [hvector]
    have hsymm := coordinatePrincipal_symmetric (chart.metricInCoordinates_posDef data (htargetInner hpoint))
    have hpair := hsymm (gradient test point)
      (WithLp.toLp 2 (fun direction : SpatialIndex => localGraph value direction.succ point))
    exact congrArg (fun scalar : ℝ => density point * scalar) (hpair.trans (real_inner_comm _ _))
  have hequality (value : IntrinsicH1 data domain hcompact) :
      IntrinsicH1.dirichletForm data hcompact value testGenerator = coordinateForm value := by
    refine UniformSpace.Completion.induction_on value (isClosed_eq hformContinuous hcontinuous) ?_
    intro generator
    let scalar := EnergyGenerator.toSmooth data hcompact generator
    have hparts (direction : SpatialIndex) :
        (localGraph generator direction.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict innerRegion]
          partialD direction ((scalar : M → ℝ) ∘ chart.chart.symm) := by
      rw [hgenerators]
      have hrestrict := restrictAmbientH1_ae outerRegion houter
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource scalar) direction.succ
      have hpartial := interiorGeneratorGraph_partial_ae chart cutoff hcutoff hsupport hsource scalar direction
      have hpartVolume : (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource scalar direction.succ :
          SpatialPoint → ℝ) =ᵐ[volume] partialD direction (zeroExtendedScalar chart (localizedScalar cutoff scalar)) := by
        simpa only [Measure.restrict_univ] using hpartial
      have hfirst : (restrictAmbientH1 outerRegion
          (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource scalar) direction.succ :
            SpatialPoint → ℝ) =ᵐ[volume.restrict innerRegion]
          partialD direction (zeroExtendedScalar chart (localizedScalar cutoff scalar)) :=
        Filter.EventuallyEq.trans
          (ae_mono (Measure.restrict_mono_set volume hsubset) hrestrict)
          (ae_restrict_of_ae hpartVolume)
      apply Filter.EventuallyEq.trans hfirst
      filter_upwards [ae_restrict_mem hinner] with point hpoint
      rw [zeroExtendedScalar_partialD_on_target chart _ direction (htargetInner hpoint)]
      have hlocal : (localizedScalar cutoff scalar) ∘ chart.chart.symm =ᶠ[𝓝 point]
          (scalar : M → ℝ) ∘ chart.chart.symm := by
        filter_upwards [isOpen_ball.mem_nhds hpoint.1] with other hother
        change cutoff (chart.chart.symm other) * (scalar : M → ℝ) (chart.chart.symm other) = _
        rw [hone other hother, one_mul]
        rfl
      unfold partialD
      rw [hlocal.fderiv_eq]
    have hgradient : (fun point => WithLp.toLp 2
        (fun direction : SpatialIndex => localGraph generator direction.succ point) : SpatialPoint → SpatialPoint)
        =ᵐ[volume.restrict innerRegion] gradient ((scalar : M → ℝ) ∘ chart.chart.symm) := by
      filter_upwards [ae_all_iff.mpr hparts] with point hpoint
      ext direction
      simpa only [partialD, partialDerivative, spatialDirection] using
        (hpoint direction).trans (gradient_coordinate_apply _ _ direction).symm
    rw [chart.generator_dirichletForm_coordinateTest data hcompact hinterior generator test
      htest.1 htest.2.1 htestTarget hdomain, hformula]
    calc
      (∫ point in chart.chart.target, density point * inner ℝ
          (coefficient point (gradient ((scalar : M → ℝ) ∘ chart.chart.symm) point)) (gradient test point)) =
          ∫ point in innerRegion, density point * inner ℝ
            (coefficient point (gradient ((scalar : M → ℝ) ∘ chart.chart.symm) point)) (gradient test point) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero chart.chart.open_target.measurableSet htargetInner
        intro point hpoint
        have hnot : point ∉ tsupport test := fun h => hpoint.2 (htest.2.2 h)
        have hzero : gradient test point = 0 := by
          unfold gradient
          rw [fderiv_of_notMem_tsupport ℝ hnot, map_zero]
        rw [hzero, inner_zero_right, mul_zero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hgradient] with point hpoint
        rw [hpoint]
  exact (hequality function).trans (hformula function)

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
