module

public import JSPPenrose.SurfaceAffineCutoff
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
A finite collection of genuine surface-chart cores can be made
simultaneously regular by arbitrarily small smooth cutoff perturbations.
Previously regular compact sets and strict value barriers are retained.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceAffineCutoff

noncomputable section

open Bundle Filter Function Manifold Set
open scoped BigOperators Classical ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

structure ChartCore where
  center : S
  cutoff : S → ℝ
  cutoff_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ cutoff
  cutoff_support : tsupport cutoff ⊆ (extChartAt (𝓡 2) center).source
  core : Set S
  core_compact : IsCompact core
  core_source : core ⊆ (extChartAt (𝓡 2) center).source
  cutoff_one : ∀ point ∈ core, cutoff =ᶠ[𝓝 point] (fun _ => (1 : ℝ))

theorem exists_chartCore {point : S} {neighborhood : Set S}
    (hopen : IsOpen neighborhood) (hpoint : point ∈ neighborhood) :
    ∃ patch : ChartCore (S := S), point ∈ interior patch.core ∧
      tsupport patch.cutoff ⊆ neighborhood := by
  obtain ⟨bump, _, hsupport⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) point).mem_iff.mp (hopen.mem_nhds hpoint)
  letI : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace SurfacePoint S
  obtain ⟨inner, hinner, hinside, hinnerSource⟩ :=
    exists_compact_subset (isOpen_extChartAt_source (I := 𝓡 2) point)
      (mem_extChartAt_source (I := 𝓡 2) point)
  have hgood : {other | bump other = 1} ∩ interior inner ∈ 𝓝 point :=
    inter_mem bump.eventuallyEq_one (isOpen_interior.mem_nhds hinside)
  obtain ⟨openSet, hsubset, hopenSet, hmem⟩ := mem_nhds_iff.mp hgood
  obtain ⟨core, hcompact, hcoreInside, hcoreSubset⟩ := exists_compact_subset hopenSet hmem
  refine ⟨{
    center := point
    cutoff := bump
    cutoff_smooth := bump.contMDiff
    cutoff_support := bump.tsupport_subset_extChartAt_source
    core := core
    core_compact := hcompact
    core_source := hcoreSubset.trans ((hsubset.trans inter_subset_right).trans
      (interior_subset.trans hinnerSource))
    cutoff_one := ?_
  }, hcoreInside, hsupport⟩
  intro other hother
  filter_upwards [hopenSet.mem_nhds (hcoreSubset hother)] with near hnear
  exact (hsubset hnear).1

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_core_regular_step (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (patch : ChartCore (S := S)) {function : S → ℝ}
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    {protectedSet : Set S} (hprotected : IsCompact protectedSet)
    (hregular : ∀ point ∈ protectedSet, function point = 0 → mvfderiv (I := 𝓡 2) function point ≠ 0)
    {barrierSet : Set S} (hbarrierCompact : IsCompact barrierSet) {threshold : ℝ}
    (hbarrier : ∀ point ∈ barrierSet, threshold < function point)
    {size : ℝ} (hsize : 0 < size) :
    ∃ parameter : SpatialPoint, ‖parameter‖ < size ∧
      (∀ point ∈ protectedSet ∪ patch.core,
        function point + coordinateAffine patch.center patch.cutoff parameter point = 0 →
          mvfderiv (I := 𝓡 2)
            (fun other => function other + coordinateAffine patch.center patch.cutoff parameter other) point ≠ 0) ∧
      ∀ point ∈ barrierSet, threshold <
        function point + coordinateAffine patch.center patch.cutoff parameter point := by
  let directions := affineDirections patch.center patch.cutoff
  have hdirections : ∀ index : Fin 3, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (directions index) :=
    affineDirections_smooth patch.center patch.cutoff_smooth patch.cutoff_support
  have hregularNear := surface.eventually_regular_linearPerturbation data hfunction hdirections
    hprotected hregular
  have hbarrierNear := EmbeddedSurface.eventually_positive_linearPerturbation hfunction.continuous
    (fun index => (hdirections index).continuous) hbarrierCompact hbarrier
  have hparameterNear : ∀ᶠ parameter : SpatialPoint in 𝓝 0,
      (∀ point ∈ protectedSet,
        function point + coordinateAffine patch.center patch.cutoff parameter point = 0 →
          mvfderiv (I := 𝓡 2)
            (fun other => function other + coordinateAffine patch.center patch.cutoff parameter other) point ≠ 0) ∧
      ∀ point ∈ barrierSet, threshold < function point +
        coordinateAffine patch.center patch.cutoff parameter point := by
    have hmap : Tendsto (WithLp.ofLp : SpatialPoint → Fin 3 → ℝ) (𝓝 0) (𝓝 0) := by
      simpa only [WithLp.ofLp_zero] using
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).continuousAt
          (x := (0 : SpatialPoint))).tendsto
    have hnear := hmap.eventually (hregularNear.and hbarrierNear)
    filter_upwards [hnear] with parameter hparameter
    rw [← perturbation_eq_linearPerturbation patch.center patch.cutoff function parameter] at hparameter
    exact hparameter
  obtain ⟨radius, hradius, hball⟩ := Metric.eventually_nhds_iff.mp hparameterNear
  obtain ⟨parameter, hparameter, hnewRegular⟩ := exists_small_core_regular_perturbation patch.center
    patch.cutoff_smooth hfunction patch.cutoff_support patch.core_source patch.cutoff_one
    (lt_min hsize hradius)
  have hpreserved := hball (y := parameter) (by
    rw [dist_zero_right]
    exact hparameter.trans_le (min_le_right _ _))
  refine ⟨parameter, hparameter.trans_le (min_le_left _ _), ?_, hpreserved.2⟩
  intro point hpoint
  rcases hpoint with hpoint | hpoint
  · exact hpreserved.1 point hpoint
  · exact hnewRegular point hpoint

def finiteCorrection {ι : Type*} [DecidableEq ι] (indices : Finset ι)
    (patch : ι → ChartCore (S := S)) (parameters : ι → SpatialPoint) : S → ℝ :=
  fun point => ∑ index ∈ indices,
    coordinateAffine (patch index).center (patch index).cutoff (parameters index) point

theorem finiteCorrection_smooth {ι : Type*} [DecidableEq ι] (indices : Finset ι)
    (patch : ι → ChartCore (S := S)) (parameters : ι → SpatialPoint) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (finiteCorrection indices patch parameters) :=
  ContMDiff.sum (fun index _ => coordinateAffine_smooth (patch index).center
    (patch index).cutoff_smooth (patch index).cutoff_support (parameters index))

theorem exists_finite_regular_correction (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {ι : Type*} [DecidableEq ι] (indices : Finset ι) (patch : ι → ChartCore (S := S))
    {function : S → ℝ} (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    {protectedSet : Set S} (hprotected : IsCompact protectedSet)
    (hregular : ∀ point ∈ protectedSet, function point = 0 → mvfderiv (I := 𝓡 2) function point ≠ 0)
    {barrierSet : Set S} (hbarrierCompact : IsCompact barrierSet) {threshold : ℝ}
    (hbarrier : ∀ point ∈ barrierSet, threshold < function point)
    {size : ℝ} (hsize : 0 < size) :
    ∃ parameters : ι → SpatialPoint,
      (∀ index ∈ indices, ‖parameters index‖ < size) ∧
      (∀ point ∈ protectedSet ∪ ⋃ index ∈ indices, (patch index).core,
        function point + finiteCorrection indices patch parameters point = 0 →
          mvfderiv (I := 𝓡 2)
            (fun other => function other + finiteCorrection indices patch parameters other) point ≠ 0) ∧
      ∀ point ∈ barrierSet, threshold <
        function point + finiteCorrection indices patch parameters point := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_, ?_⟩
    · simpa [finiteCorrection] using hregular
    · simpa only [finiteCorrection, Finset.sum_empty, add_zero] using hbarrier
  | @insert index indices hindex inductionHypothesis =>
    obtain ⟨parameters, hparameters, hpreviousRegular, hpreviousBarrier⟩ := inductionHypothesis
    let previous := fun point => function point + finiteCorrection indices patch parameters point
    have hpreviousSmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ previous :=
      hfunction.add (finiteCorrection_smooth indices patch parameters)
    have hpreviousCompact : IsCompact (protectedSet ∪ ⋃ other ∈ indices, (patch other).core) :=
      hprotected.union (indices.isCompact_biUnion (fun other _ => (patch other).core_compact))
    obtain ⟨parameter, hparameter, hnewRegular, hnewBarrier⟩ := exists_core_regular_step surface data
      (patch index) hpreviousSmooth hpreviousCompact hpreviousRegular hbarrierCompact hpreviousBarrier hsize
    let updated := Function.update parameters index parameter
    have hcorrection : (fun point => function point + finiteCorrection (insert index indices) patch updated point) =
        (fun point => previous point + coordinateAffine (patch index).center (patch index).cutoff parameter point) := by
      funext point
      simp only [finiteCorrection, Finset.sum_insert hindex, updated, Function.update_self]
      have hsum : (∑ other ∈ indices,
          coordinateAffine (patch other).center (patch other).cutoff
            (Function.update parameters index parameter other) point) =
          ∑ other ∈ indices, coordinateAffine (patch other).center (patch other).cutoff
            (parameters other) point := by
        apply Finset.sum_congr rfl
        intro other hother
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hother hindex)]
      rw [hsum]
      change function point + (coordinateAffine (patch index).center (patch index).cutoff parameter point +
        finiteCorrection indices patch parameters point) = _
      dsimp only [previous]
      ring
    refine ⟨updated, ?_, ?_, ?_⟩
    · intro other hother
      rcases Finset.mem_insert.mp hother with rfl | hother
      · simpa only [updated, Function.update_self] using hparameter
      · simpa only [updated, Function.update_of_ne (ne_of_mem_of_not_mem hother hindex)] using
          hparameters other hother
    · have hsets : protectedSet ∪ (⋃ other ∈ insert index indices, (patch other).core) =
          (protectedSet ∪ ⋃ other ∈ indices, (patch other).core) ∪ (patch index).core := by
        ext point
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert]
        aesop
      intro point hpoint hzero
      have hzeroNew : previous point +
          coordinateAffine (patch index).center (patch index).cutoff parameter point = 0 := by
        rw [← congrFun hcorrection point]
        exact hzero
      have hregularNew := hnewRegular point (hsets ▸ hpoint) hzeroNew
      have hderivative := congrArg
        (fun value : S → ℝ => mvfderiv (I := 𝓡 2) value point) hcorrection
      exact hderivative.symm ▸ hregularNew
    · intro point hpoint
      have hvalue := hnewBarrier point hpoint
      rw [← congrFun hcorrection point] at hvalue
      exact hvalue

end

end JSPPenrose.SurfaceAffineCutoff
