module

public import JSPPenrose.SurfaceCoordinateEnergy
public import EllipticPdes.Regularity.Local.WeakSolution
public import EllipticPdes.Regularity.RestrictedDiffQuotient

/-!
Actual localized surface functions define bounded maps into closed
Euclidean weak-H1 graph spaces, and hence compact local L2 maps.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

def localCoordinateFunction (center : S) (cutoff function : smoothFunctions S) : SurfacePoint → ℝ :=
  EmbeddedSurface.surfaceCoordinateTest center (localizedFunction cutoff function)

theorem localCoordinateFunction_add (center : S) (cutoff first second : smoothFunctions S) :
    localCoordinateFunction center cutoff (first + second) =
      localCoordinateFunction center cutoff first + localCoordinateFunction center cutoff second := by
  funext coordinate
  by_cases htarget : coordinate ∈ (extChartAt (𝓡 2) center).target
  · simp only [localCoordinateFunction, EmbeddedSurface.surfaceCoordinateTest,
      indicator_of_mem htarget, Function.comp_apply, localizedFunction, Pi.add_apply]
    change (cutoff : S → ℝ) _ * ((first : S → ℝ) _ + (second : S → ℝ) _) =
      (cutoff : S → ℝ) _ * (first : S → ℝ) _ + (cutoff : S → ℝ) _ * (second : S → ℝ) _
    ring
  · simp only [localCoordinateFunction, EmbeddedSurface.surfaceCoordinateTest,
      indicator_of_notMem htarget, Pi.add_apply, zero_add]

theorem localCoordinateFunction_smul (center : S) (cutoff : smoothFunctions S)
    (scalar : ℝ) (function : smoothFunctions S) :
    localCoordinateFunction center cutoff (scalar • function) =
      scalar • localCoordinateFunction center cutoff function := by
  funext coordinate
  by_cases htarget : coordinate ∈ (extChartAt (𝓡 2) center).target
  · simp only [localCoordinateFunction, EmbeddedSurface.surfaceCoordinateTest,
      indicator_of_mem htarget, Function.comp_apply, localizedFunction, Pi.smul_apply, smul_eq_mul]
    change (cutoff : S → ℝ) _ * (scalar * (function : S → ℝ) _) =
      scalar * ((cutoff : S → ℝ) _ * (function : S → ℝ) _)
    ring
  · simp only [localCoordinateFunction, EmbeddedSurface.surfaceCoordinateTest,
      indicator_of_notMem htarget, Pi.smul_apply, smul_zero]

theorem localCoordinateFunction_isTestFn (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (function : smoothFunctions S) :
    IsTestFn (univ : Set SurfacePoint) (localCoordinateFunction center cutoff function) := by
  have hcompact : HasCompactSupport (localizedFunction cutoff function : S → ℝ) :=
    HasCompactSupport.of_compactSpace _
  have hlocalizedSource : tsupport (localizedFunction cutoff function : S → ℝ) ⊆
      (extChartAt (𝓡 2) center).source := tsupport_mul_subset_left.trans hsource
  exact ⟨EmbeddedSurface.surfaceCoordinateTest_contDiff center _
      (localizedFunction cutoff function).property hcompact hlocalizedSource,
    EmbeddedSurface.surfaceCoordinateTest_hasCompactSupport center _ hcompact hlocalizedSource,
    subset_univ _⟩

theorem localTestGraph_congr {first second : SurfacePoint → ℝ}
    (hfirst : IsTestFn (univ : Set SurfacePoint) first)
    (hsecond : IsTestFn (univ : Set SurfacePoint) second) (hequal : first = second) :
    hfirst.testGraph = hsecond.testGraph := by
  cases hequal
  rfl

def localGeneratorGraph (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    smoothFunctions S →ₗ[ℝ] H1amb (univ : Set SurfacePoint) where
  toFun function := (localCoordinateFunction_isTestFn center cutoff hsource function).testGraph
  map_add' first second := by
    let hfirst := localCoordinateFunction_isTestFn center cutoff hsource first
    let hsecond := localCoordinateFunction_isTestFn center cutoff hsource second
    exact (localTestGraph_congr
      (localCoordinateFunction_isTestFn center cutoff hsource (first + second))
      (hfirst.add hsecond) (localCoordinateFunction_add center cutoff first second)).trans
        (hfirst.testGraph_add hsecond).symm
  map_smul' scalar function := by
    let hfunction := localCoordinateFunction_isTestFn center cutoff hsource function
    exact (localTestGraph_congr
      (localCoordinateFunction_isTestFn center cutoff hsource (scalar • function))
      (hfunction.const_smul scalar) (localCoordinateFunction_smul center cutoff scalar function)).trans
        (hfunction.testGraph_const_smul scalar).symm

theorem localGeneratorGraph_mem_W12 (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (function : smoothFunctions S) :
    localGeneratorGraph center cutoff hsource function ∈ W12 (univ : Set SurfacePoint) :=
  testGraph_mem_W12 (localCoordinateFunction_isTestFn center cutoff hsource function)

theorem localGeneratorGraph_value_ae (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (function : smoothFunctions S) :
    (localGeneratorGraph center cutoff hsource function 0 : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (univ : Set SurfacePoint)] localCoordinateFunction center cutoff function := by
  change ((localCoordinateFunction_isTestFn center cutoff hsource function).testGraph 0 :
      SurfacePoint → ℝ) =ᵐ[volume.restrict (univ : Set SurfacePoint)] _
  rw [IsTestFn.testGraph_zero]
  exact (localCoordinateFunction_isTestFn center cutoff hsource function).coeFn_testCls

theorem localGeneratorGraph_partial_ae (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (function : smoothFunctions S) (index : Fin 2) :
    (localGeneratorGraph center cutoff hsource function index.succ : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (univ : Set SurfacePoint)]
        partialD index (localCoordinateFunction center cutoff function) := by
  change ((localCoordinateFunction_isTestFn center cutoff hsource function).testGraph index.succ :
      SurfacePoint → ℝ) =ᵐ[volume.restrict (univ : Set SurfacePoint)] _
  rw [IsTestFn.testGraph_succ]
  exact (localCoordinateFunction_isTestFn center cutoff hsource function).coeFn_partialCls index

theorem localGeneratorGraph_norm_sq (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (function : smoothFunctions S) :
    ‖localGeneratorGraph center cutoff hsource function‖ ^ 2 =
      ∫ coordinate, coordinateEnergyDensity (localCoordinateFunction center cutoff function) coordinate := by
  let graph := localGeneratorGraph center cutoff hsource function
  let coordinateFunction := localCoordinateFunction center cutoff function
  let htest := localCoordinateFunction_isTestFn center cutoff hsource function
  have hvalue : ‖graph 0‖ ^ 2 = ∫ coordinate, coordinateFunction coordinate ^ 2 := by
    rw [L2.norm_sq_eq_integral_sq]
    have hequal : (∫ coordinate, (graph 0 : SurfacePoint → ℝ) coordinate ^ 2
        ∂volume.restrict (univ : Set SurfacePoint)) =
        ∫ coordinate, coordinateFunction coordinate ^ 2 ∂volume.restrict (univ : Set SurfacePoint) := by
      apply integral_congr_ae
      filter_upwards [localGeneratorGraph_value_ae center cutoff hsource function] with coordinate hcoordinate
      exact congrArg (fun value : ℝ => value ^ 2) hcoordinate
    simpa only [Measure.restrict_univ] using hequal
  have hpartial (index : Fin 2) :
      ‖graph index.succ‖ ^ 2 = ∫ coordinate, partialD index coordinateFunction coordinate ^ 2 := by
    rw [L2.norm_sq_eq_integral_sq]
    have hequal : (∫ coordinate, (graph index.succ : SurfacePoint → ℝ) coordinate ^ 2
        ∂volume.restrict (univ : Set SurfacePoint)) =
        ∫ coordinate, partialD index coordinateFunction coordinate ^ 2
          ∂volume.restrict (univ : Set SurfacePoint) := by
      apply integral_congr_ae
      filter_upwards [localGeneratorGraph_partial_ae center cutoff hsource function index]
        with coordinate hcoordinate
      exact congrArg (fun value : ℝ => value ^ 2) hcoordinate
    simpa only [Measure.restrict_univ] using hequal
  have hvalueIntegrable : Integrable (fun coordinate => coordinateFunction coordinate ^ 2) volume := by
    have hmem : MemLp coordinateFunction 2 volume := by
      simpa only [Measure.restrict_univ] using htest.mem_lp
    exact hmem.integrable_sq
  have hpartialIntegrable (index : Fin 2) :
      Integrable (fun coordinate => partialD index coordinateFunction coordinate ^ 2) volume := by
    have hmem : MemLp (partialD index coordinateFunction) 2 volume := by
      simpa only [Measure.restrict_univ] using htest.memLp_partialD index
    exact hmem.integrable_sq
  have hderivative (coordinate : SurfacePoint) :
      ‖fderiv ℝ coordinateFunction coordinate‖ ^ 2 =
        ∑ index, partialD index coordinateFunction coordinate ^ 2 :=
    CompactSupportRellich.norm_sq_clm_eq_sum_apply_single _
  change ‖graph‖ ^ 2 = _
  rw [H1amb.norm_sq_eq]
  change ‖graph 0‖ ^ 2 + ∑ index : Fin 2, ‖graph index.succ‖ ^ 2 = _
  rw [hvalue]
  simp_rw [hpartial]
  rw [← integral_finsetSum Finset.univ (fun index _ => hpartialIntegrable index),
    ← integral_add hvalueIntegrable (integrable_finsetSum _ (fun index _ => hpartialIntegrable index))]
  apply integral_congr_ae
  exact Eventually.of_forall fun coordinate => by
    change coordinateFunction coordinate ^ 2 +
      ∑ index, partialD index coordinateFunction coordinate ^ 2 = _
    rw [coordinateEnergyDensity, hderivative]

theorem exists_localGeneratorGraph_bound (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ function : smoothFunctions S,
      ‖localGeneratorGraph center cutoff hsource function‖ ^ 2 ≤
        bound * energyPairing surface data function function := by
  obtain ⟨bound, hbound, hestimate⟩ :=
    exists_local_coordinateEnergy_integral_bound surface data center cutoff hsource
  refine ⟨bound, hbound, ?_⟩
  intro function
  rw [localGeneratorGraph_norm_sq]
  exact hestimate function

def localGraphClosure (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    Submodule ℝ (H1amb (univ : Set SurfacePoint)) :=
  (localGeneratorGraph center cutoff hsource).range.topologicalClosure

instance localGraphClosure_complete (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    CompleteSpace (localGraphClosure center cutoff hsource) := by
  unfold localGraphClosure
  infer_instance

theorem localGraphClosure_mem_W12 (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (value : localGraphClosure center cutoff hsource) :
    (value : H1amb (univ : Set SurfacePoint)) ∈ W12 (univ : Set SurfacePoint) := by
  have hcontains : (localGeneratorGraph center cutoff hsource).range ≤ W12 (univ : Set SurfacePoint) := by
    rintro _ ⟨function, rfl⟩
    exact localGeneratorGraph_mem_W12 center cutoff hsource function
  exact (localGeneratorGraph center cutoff hsource).range.topologicalClosure_minimal hcontains
    (Submodule.isClosed_orthogonal _) value.property

def energyLocalGraphLinear (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    EnergyGenerator surface data →ₗ[ℝ] localGraphClosure center cutoff hsource where
  toFun function := ⟨localGeneratorGraph center cutoff hsource (EnergyGenerator.toSmooth surface data function),
    (localGeneratorGraph center cutoff hsource).range.le_topologicalClosure
      ⟨EnergyGenerator.toSmooth surface data function, rfl⟩⟩
  map_add' first second := by
    apply Subtype.ext
    exact (localGeneratorGraph center cutoff hsource).map_add _ _
  map_smul' scalar function := by
    apply Subtype.ext
    exact (localGeneratorGraph center cutoff hsource).map_smul scalar _

def energyLocalGraph (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    EnergyGenerator surface data →L[ℝ] localGraphClosure center cutoff hsource := by
  let estimates := exists_localGeneratorGraph_bound surface data center cutoff hsource
  let bound := Classical.choose estimates
  have hbound : 0 ≤ bound := (Classical.choose_spec estimates).1
  have hestimate := (Classical.choose_spec estimates).2
  apply (energyLocalGraphLinear surface data center cutoff hsource).mkContinuous (Real.sqrt bound)
  intro function
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  change ‖localGeneratorGraph center cutoff hsource (EnergyGenerator.toSmooth surface data function)‖ ^ 2 ≤
    (Real.sqrt bound * ‖function‖) ^ 2
  rw [mul_pow, Real.sq_sqrt hbound, EnergyGenerator.norm_sq]
  exact hestimate (EnergyGenerator.toSmooth surface data function)

def H1.localGraph (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    H1 surface data →L[ℝ] localGraphClosure center cutoff hsource :=
  (energyLocalGraph surface data center cutoff hsource).fromCompletion

theorem H1.localGraph_coe (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (function : EnergyGenerator surface data) :
    ((H1.localGraph surface data center cutoff hsource function : localGraphClosure center cutoff hsource) :
        H1amb (univ : Set SurfacePoint)) =
      localGeneratorGraph center cutoff hsource (EnergyGenerator.toSmooth surface data function) := by
  rw [H1.localGraph, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

def localGraphValue (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    localGraphClosure center cutoff hsource →L[ℝ] EucL2 2 :=
  (EllipticPdes.Regularity.extendL2 MeasurableSet.univ).toContinuousLinearMap.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => L2D (univ : Set SurfacePoint)) 0).comp
      (localGraphClosure center cutoff hsource).subtypeL)

def localGraphPartial (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) (index : Fin 2) :
    localGraphClosure center cutoff hsource →L[ℝ] EucL2 2 :=
  (EllipticPdes.Regularity.extendL2 MeasurableSet.univ).toContinuousLinearMap.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => L2D (univ : Set SurfacePoint)) index.succ).comp
      (localGraphClosure center cutoff hsource).subtypeL)

theorem localGraphValue_hasWeakGrad (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (value : localGraphClosure center cutoff hsource) :
    HasWeakGradOn univ (localGraphValue center cutoff hsource value)
      (fun index => localGraphPartial center cutoff hsource index value) := by
  have h := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12
    (localGraphClosure_mem_W12 center cutoff hsource value)
  apply h.congr_ae
  · change (fun coordinate => ((value : H1amb (univ : Set SurfacePoint)) 0 : SurfacePoint → ℝ) coordinate)
      =ᵐ[volume.restrict (univ : Set SurfacePoint)]
        (EllipticPdes.Regularity.extendL2 MeasurableSet.univ
          ((value : H1amb (univ : Set SurfacePoint)) 0) : SurfacePoint → ℝ)
    simpa only [Measure.restrict_univ, indicator_univ] using
      (EllipticPdes.Regularity.coeFn_extendL2 MeasurableSet.univ
        ((value : H1amb (univ : Set SurfacePoint)) 0)).symm
  · intro index
    change (fun coordinate => ((value : H1amb (univ : Set SurfacePoint)) index.succ :
        SurfacePoint → ℝ) coordinate) =ᵐ[volume.restrict (univ : Set SurfacePoint)]
      (EllipticPdes.Regularity.extendL2 MeasurableSet.univ
        ((value : H1amb (univ : Set SurfacePoint)) index.succ) : SurfacePoint → ℝ)
    simpa only [Measure.restrict_univ, indicator_univ] using
      (EllipticPdes.Regularity.coeFn_extendL2 MeasurableSet.univ
        ((value : H1amb (univ : Set SurfacePoint)) index.succ)).symm

theorem localGraphValue_fixed_support (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ value : localGraphClosure center cutoff hsource,
      ∀ᵐ coordinate ∂volume, coordinate ∉ closedBall (0 : SurfacePoint) radius →
        localGraphValue center cutoff hsource value coordinate = 0 := by
  have hcompact : IsCompact ((extChartAt (𝓡 2) center) '' tsupport (cutoff : S → ℝ)) :=
    (HasCompactSupport.of_compactSpace (cutoff : S → ℝ)).image_of_continuousOn
      ((continuousOn_extChartAt center).mono hsource)
  obtain ⟨radius, hradius, hball⟩ := hcompact.isBounded.subset_closedBall_lt 0 (0 : SurfacePoint)
  let outside := (closedBall (0 : SurfacePoint) radius)ᶜ
  let outsideValue : H1amb (univ : Set SurfacePoint) →L[ℝ] L2D outside :=
    (EllipticPdes.Regularity.restrictL2 (Ω := outside)).comp
      ((EllipticPdes.Regularity.extendL2 MeasurableSet.univ).toContinuousLinearMap.comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => L2D (univ : Set SurfacePoint)) 0))
  have hclosed : IsClosed {value : H1amb (univ : Set SurfacePoint) | outsideValue value = 0} :=
    isClosed_eq outsideValue.continuous continuous_const
  have hcontains : ((localGeneratorGraph center cutoff hsource).range : Set (H1amb (univ : Set SurfacePoint))) ⊆
      {value : H1amb (univ : Set SurfacePoint) | outsideValue value = 0} := by
    rintro _ ⟨function, rfl⟩
    apply Lp.ext
    have hvalue := localGeneratorGraph_value_ae center cutoff hsource function
    have hvalueVolume : (localGeneratorGraph center cutoff hsource function 0 : SurfacePoint → ℝ)
        =ᵐ[volume] localCoordinateFunction center cutoff function := by
      simpa only [Measure.restrict_univ] using hvalue
    have hboundSupport : tsupport (localCoordinateFunction center cutoff function) ⊆
        closedBall (0 : SurfacePoint) radius :=
      (EmbeddedSurface.surfaceCoordinateTest_tsupport_subset center
        (localizedFunction cutoff function) (HasCompactSupport.of_compactSpace _)
        (tsupport_mul_subset_left.trans hsource)).trans
          ((image_mono tsupport_mul_subset_left).trans hball)
    have hextended := ae_restrict_of_ae (s := outside)
      (EllipticPdes.Regularity.coeFn_extendL2 MeasurableSet.univ
        (localGeneratorGraph center cutoff hsource function 0))
    have hrestriction := EllipticPdes.Regularity.coeFn_restrictL2 (Ω := outside)
      (EllipticPdes.Regularity.extendL2 MeasurableSet.univ
        (localGeneratorGraph center cutoff hsource function 0))
    filter_upwards [ae_restrict_of_ae (s := outside) hvalueVolume, hextended, hrestriction,
      ae_restrict_mem isClosed_closedBall.measurableSet.compl,
      Lp.coeFn_zero ℝ 2 (volume.restrict outside)]
      with coordinate hvalue hextended hrestriction houtside hzero
    change EllipticPdes.Regularity.restrictL2
      (EllipticPdes.Regularity.extendL2 MeasurableSet.univ
        (localGeneratorGraph center cutoff hsource function 0)) coordinate = _
    rw [hrestriction, hextended, indicator_univ, hvalue, hzero]
    exact image_eq_zero_of_notMem_tsupport (fun h => houtside (hboundSupport h))
  refine ⟨radius, hradius, ?_⟩
  intro value
  have hmember : (value : H1amb (univ : Set SurfacePoint)) ∈
      closure ((localGeneratorGraph center cutoff hsource).range : Set (H1amb (univ : Set SurfacePoint))) := by
    change (value : H1amb (univ : Set SurfacePoint)) ∈
      ((localGeneratorGraph center cutoff hsource).range.topologicalClosure : Set (H1amb (univ : Set SurfacePoint)))
    exact value.property
  have hequal : outsideValue value = 0 := closure_minimal hcontains hclosed hmember
  have hzero : (outsideValue value : SurfacePoint → ℝ) =ᵐ[volume.restrict outside] 0 := by
    rw [hequal]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict outside)
  have hrestriction := EllipticPdes.Regularity.coeFn_restrictL2 (Ω := outside)
    (localGraphValue center cutoff hsource value)
  have hlocalZero : (localGraphValue center cutoff hsource value : SurfacePoint → ℝ)
      =ᵐ[volume.restrict outside] 0 := by
    filter_upwards [hzero, hrestriction] with coordinate hzeroPoint hrestrictionPoint
    change EllipticPdes.Regularity.restrictL2 (localGraphValue center cutoff hsource value) coordinate = 0
      at hzeroPoint
    exact hrestrictionPoint.symm.trans hzeroPoint
  exact (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hlocalZero

theorem localGraphValue_isCompactOperator (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    IsCompactOperator (localGraphValue center cutoff hsource) := by
  obtain ⟨radius, _, hsupport⟩ := localGraphValue_fixed_support center cutoff hsource
  exact CompactSupportRellich.isCompactOperator_of_fixed_support_weak_H1
    (localGraphValue center cutoff hsource) (localGraphPartial center cutoff hsource)
    radius hsupport (localGraphValue_hasWeakGrad center cutoff hsource)

def H1.localValue (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    H1 surface data →L[ℝ] EucL2 2 :=
  (localGraphValue center cutoff hsource).comp (H1.localGraph surface data center cutoff hsource)

theorem H1.localValue_isCompactOperator (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    IsCompactOperator (H1.localValue surface data center cutoff hsource) :=
  (localGraphValue_isCompactOperator center cutoff hsource).comp_clm
    (H1.localGraph surface data center cutoff hsource)

theorem H1.localValue_coe_ae (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source)
    (function : EnergyGenerator surface data) :
    (H1.localValue surface data center cutoff hsource function : SurfacePoint → ℝ)
      =ᵐ[volume] localCoordinateFunction center cutoff (EnergyGenerator.toSmooth surface data function) := by
  have hextended := EllipticPdes.Regularity.coeFn_extendL2 MeasurableSet.univ
    (localGeneratorGraph center cutoff hsource (EnergyGenerator.toSmooth surface data function) 0)
  have hvalue := localGeneratorGraph_value_ae center cutoff hsource (EnergyGenerator.toSmooth surface data function)
  change (localGraphValue center cutoff hsource
    (H1.localGraph surface data center cutoff hsource function) : SurfacePoint → ℝ) =ᵐ[volume] _
  change (EllipticPdes.Regularity.extendL2 MeasurableSet.univ
    (((H1.localGraph surface data center cutoff hsource function : localGraphClosure center cutoff hsource) :
      H1amb (univ : Set SurfacePoint)) 0) : SurfacePoint → ℝ) =ᵐ[volume] _
  rw [H1.localGraph_coe]
  exact Filter.EventuallyEq.trans (by simpa only [indicator_univ] using hextended)
    (by simpa only [Measure.restrict_univ] using hvalue)

end

end JSPPenrose.SurfaceEnergy
