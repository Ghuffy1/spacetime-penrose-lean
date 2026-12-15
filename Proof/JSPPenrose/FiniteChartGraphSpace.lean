module

public import JSPPenrose.CompactSupportRellich
public import JSPPenrose.CompactVariationalResolvent
public import JSPPenrose.AnalyticPatchCoordinates
public import EllipticPdes.Regularity.RestrictedDiffQuotient
public import EllipticPdes.Regularity.Local.WeakSolution
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
A finite family of localized weak H1 graphs has a compact value map
after bounded linear reconstruction. The energy space is the actual
closure of its smooth generating graphs. The hypothesis on each local
piece specifies its weak derivative and fixed support, while Rellich
compactness is a conclusion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FiniteChartGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding

variable {index : Type*} [Fintype index]

abbrev Ambient (index : Type*) [Fintype index] :=
  PiLp 2 (fun _ : index => H1amb (univ : Set SpatialPoint))

def graphClosure {generator : Type*} [AddCommGroup generator] [Module ℝ generator]
    (graph : generator →ₗ[ℝ] Ambient index) : Submodule ℝ (Ambient index) :=
  graph.range.topologicalClosure

theorem isClosed_graphClosure {generator : Type*} [AddCommGroup generator] [Module ℝ generator]
    (graph : generator →ₗ[ℝ] Ambient index) :
    IsClosed (graphClosure graph : Set (Ambient index)) :=
  Submodule.isClosed_topologicalClosure _

instance completeSpace_graphClosure {generator : Type*} [AddCommGroup generator] [Module ℝ generator]
    (graph : generator →ₗ[ℝ] Ambient index) : CompleteSpace (graphClosure graph) := by
  unfold graphClosure
  infer_instance

theorem component_mem_W12 {generator : Type*} [AddCommGroup generator] [Module ℝ generator]
    (graph : generator →ₗ[ℝ] Ambient index)
    (hweak : ∀ value i, graph value i ∈ W12 (univ : Set SpatialPoint))
    (value : graphClosure graph) (i : index) :
    (value : Ambient index) i ∈ W12 (univ : Set SpatialPoint) := by
  let component : Ambient index →L[ℝ] H1amb (univ : Set SpatialPoint) :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : index => H1amb (univ : Set SpatialPoint)) i
  have hclosed : IsClosed {value : Ambient index | component value ∈ W12 (univ : Set SpatialPoint)} :=
    (Submodule.isClosed_orthogonal _).preimage component.continuous
  have hcontain : graph.range ≤ (W12 (univ : Set SpatialPoint)).comap component.toLinearMap := by
    rintro _ ⟨generator, rfl⟩
    exact hweak generator i
  exact graph.range.topologicalClosure_minimal hcontain hclosed value.property

variable {H L : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

omit [CompleteSpace L] in
theorem compact_of_local_weak_H1_reconstruction
    (value : H →L[ℝ] L)
    (localValue : index → H →L[ℝ] EucL2 3)
    (localGradient : index → SpatialIndex → H →L[ℝ] EucL2 3)
    (reconstruct : index → EucL2 3 →L[ℝ] L)
    (radius : index → ℝ)
    (hsupport : ∀ i vector, ∀ᵐ point ∂volume,
      point ∉ closedBall (0 : SpatialPoint) (radius i) → localValue i vector point = 0)
    (hweak : ∀ i vector, HasWeakGradOn univ
      (localValue i vector) (fun direction => localGradient i direction vector))
    (hreconstruct : ∀ vector, value vector = ∑ i, reconstruct i (localValue i vector)) :
    IsCompactOperator value := by
  classical
  have hlocal (i : index) : IsCompactOperator (localValue i) :=
    CompactSupportRellich.isCompactOperator_of_fixed_support_weak_H1
      (localValue i) (localGradient i) (radius i) (hsupport i) (hweak i)
  have hterm (i : index) : IsCompactOperator ((reconstruct i).comp (localValue i)) :=
    (hlocal i).clm_comp (reconstruct i)
  have hsum : IsCompactOperator (∑ i, (reconstruct i).comp (localValue i)) := by
    induction (Finset.univ : Finset index) using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using
        (isCompactOperator_zero : IsCompactOperator (0 : H →L[ℝ] L))
    | @insert i indices hnotMember hinduction =>
        simpa only [Finset.sum_insert hnotMember] using (hterm i).add hinduction
  have hfunctionEqual : (value : H → L) = ∑ i, ((reconstruct i).comp (localValue i) : H → L) := by
    funext vector
    simpa only [Finset.sum_apply, ContinuousLinearMap.comp_apply] using hreconstruct vector
  rw [hfunctionEqual]
  exact hsum

omit [CompleteSpace L] in
theorem compact_valueMap_on_graphClosure
    {generator : Type*} [AddCommGroup generator] [Module ℝ generator]
    (graph : generator →ₗ[ℝ] Ambient index)
    (hweak : ∀ value i, graph value i ∈ W12 (univ : Set SpatialPoint))
    (value : Ambient index →L[ℝ] L)
    (reconstruct : index → EucL2 3 →L[ℝ] L)
    (radius : index → ℝ)
    (hsupport : ∀ i (vector : graphClosure graph), ∀ᵐ point ∂volume,
      point ∉ closedBall (0 : SpatialPoint) (radius i) →
        (((vector : Ambient index) i) 0 : SpatialPoint → ℝ) point = 0)
    (hreconstruct : ∀ vector : graphClosure graph,
      value vector = ∑ i, reconstruct i
        (Regularity.extendL2 MeasurableSet.univ (((vector : Ambient index) i) 0))) :
    IsCompactOperator (value.comp (graphClosure graph).subtypeL) := by
  let localValue (i : index) : graphClosure graph →L[ℝ] L2D (univ : Set SpatialPoint) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D (univ : Set SpatialPoint)) 0).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : index => H1amb (univ : Set SpatialPoint)) i)).comp
        (graphClosure graph).subtypeL
  let localGradient (i : index) (direction : SpatialIndex) :
      graphClosure graph →L[ℝ] L2D (univ : Set SpatialPoint) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D (univ : Set SpatialPoint)) direction.succ).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : index => H1amb (univ : Set SpatialPoint)) i)).comp
        (graphClosure graph).subtypeL
  let toWhole := (Regularity.extendL2 (d := 3) MeasurableSet.univ).toContinuousLinearMap
  let wholeValue (i : index) := toWhole.comp (localValue i)
  let wholeGradient (i : index) (direction : SpatialIndex) :=
    toWhole.comp (localGradient i direction)
  apply compact_of_local_weak_H1_reconstruction
    (value.comp (graphClosure graph).subtypeL) wholeValue wholeGradient reconstruct radius
  · intro i vector
    have hequal := Regularity.coeFn_extendL2 MeasurableSet.univ (((vector : Ambient index) i) 0)
    filter_upwards [hsupport i vector, hequal] with point hpoint hequalPoint houtside
    change Regularity.extendL2 MeasurableSet.univ (((vector : Ambient index) i) 0) point = 0
    simp only [indicator_univ] at hequalPoint
    exact hequalPoint.trans (hpoint houtside)
  · intro i vector
    have h := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12
      (component_mem_W12 graph hweak vector i)
    apply h.congr_ae
    · change (fun point => (((vector : Ambient index) i) 0 : SpatialPoint → ℝ) point)
        =ᵐ[volume.restrict (univ : Set SpatialPoint)]
          (Regularity.extendL2 MeasurableSet.univ (((vector : Ambient index) i) 0) : SpatialPoint → ℝ)
      simpa only [Measure.restrict_univ, indicator_univ] using
        (Regularity.coeFn_extendL2 MeasurableSet.univ (((vector : Ambient index) i) 0)).symm
    · intro direction
      change (fun point => (((vector : Ambient index) i) direction.succ : SpatialPoint → ℝ) point)
        =ᵐ[volume.restrict (univ : Set SpatialPoint)]
          (Regularity.extendL2 MeasurableSet.univ (((vector : Ambient index) i) direction.succ) : SpatialPoint → ℝ)
      simpa only [Measure.restrict_univ, indicator_univ] using
        (Regularity.coeFn_extendL2 MeasurableSet.univ (((vector : Ambient index) i) direction.succ)).symm
  · intro vector
    simpa only [wholeValue, ContinuousLinearMap.comp_apply, toWhole, localValue,
      PiLp.proj_apply, Submodule.subtypeL_apply, LinearIsometry.coe_toContinuousLinearMap] using hreconstruct vector

omit [CompleteSpace L] in
theorem reconstruction_on_graphClosure
    {generator : Type*} [AddCommGroup generator] [Module ℝ generator]
    (graph : generator →ₗ[ℝ] Ambient index)
    (value : Ambient index →L[ℝ] L)
    (reconstruct : index → EucL2 3 →L[ℝ] L)
    (hgenerator : ∀ generator,
      value (graph generator) = ∑ i, reconstruct i
        (Regularity.extendL2 MeasurableSet.univ (graph generator i 0))) :
    ∀ vector : graphClosure graph,
      value vector = ∑ i, reconstruct i
        (Regularity.extendL2 MeasurableSet.univ (((vector : Ambient index) i) 0)) := by
  classical
  let localValue (i : index) : Ambient index →L[ℝ] EucL2 3 :=
    (Regularity.extendL2 MeasurableSet.univ).toContinuousLinearMap.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D (univ : Set SpatialPoint)) 0).comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : index => H1amb (univ : Set SpatialPoint)) i))
  let assembled : Ambient index →L[ℝ] L := ∑ i, (reconstruct i).comp (localValue i)
  have hclosed : IsClosed {vector : Ambient index | value vector = assembled vector} :=
    isClosed_eq value.continuous assembled.continuous
  have hcontains : (graph.range : Set (Ambient index)) ⊆
      {vector : Ambient index | value vector = assembled vector} := by
    rintro _ ⟨generator, rfl⟩
    simpa only [assembled, _root_.sum_apply, ContinuousLinearMap.comp_apply, localValue,
      PiLp.proj_apply, LinearIsometry.coe_toContinuousLinearMap, mem_ofPred_eq] using hgenerator generator
  intro vector
  have hmember : (vector : Ambient index) ∈ closure (graph.range : Set (Ambient index)) := by
    change (vector : Ambient index) ∈ (graph.range.topologicalClosure : Set (Ambient index))
    exact vector.property
  have hequal := closure_minimal hcontains hclosed hmember
  simpa only [assembled, _root_.sum_apply, ContinuousLinearMap.comp_apply, localValue,
    PiLp.proj_apply, LinearIsometry.coe_toContinuousLinearMap, mem_ofPred_eq] using hequal

theorem support_on_graphClosure
    {generator : Type*} [AddCommGroup generator] [Module ℝ generator]
    (graph : generator →ₗ[ℝ] Ambient index) (radius : index → ℝ)
    (hgenerator : ∀ i generator, ∀ᵐ point ∂volume,
      point ∉ closedBall (0 : SpatialPoint) (radius i) → graph generator i 0 point = 0) :
    ∀ i (vector : graphClosure graph), ∀ᵐ point ∂volume,
      point ∉ closedBall (0 : SpatialPoint) (radius i) →
        (((vector : Ambient index) i) 0 : SpatialPoint → ℝ) point = 0 := by
  intro i
  let outside := (closedBall (0 : SpatialPoint) (radius i))ᶜ
  let localValue : Ambient index →L[ℝ] EucL2 3 :=
    (Regularity.extendL2 MeasurableSet.univ).toContinuousLinearMap.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D (univ : Set SpatialPoint)) 0).comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : index => H1amb (univ : Set SpatialPoint)) i))
  let outsideValue := (Regularity.restrictL2 (Ω := outside)).comp localValue
  have hclosed : IsClosed {vector : Ambient index | outsideValue vector = 0} :=
    isClosed_eq outsideValue.continuous continuous_const
  have hcontains : (graph.range : Set (Ambient index)) ⊆
      {vector : Ambient index | outsideValue vector = 0} := by
    rintro _ ⟨generator, rfl⟩
    apply Lp.ext
    have houtside : ∀ᵐ point ∂volume.restrict outside, point ∈ outside :=
      ae_restrict_mem isClosed_closedBall.measurableSet.compl
    have hzero := ae_restrict_of_ae (s := outside) (hgenerator i generator)
    have hlocal := ae_restrict_of_ae (s := outside)
      (Regularity.coeFn_extendL2 MeasurableSet.univ (graph generator i 0))
    have hrestriction := Regularity.coeFn_restrictL2 (Ω := outside)
      (Regularity.extendL2 MeasurableSet.univ (graph generator i 0))
    filter_upwards [hzero, houtside, hlocal, hrestriction, Lp.coeFn_zero ℝ 2 (volume.restrict outside)]
      with point hzeroPoint houtsidePoint hlocalPoint hrestrictionPoint hnull
    change Regularity.restrictL2
      (Regularity.extendL2 MeasurableSet.univ (graph generator i 0)) point = _
    rw [hrestrictionPoint, hlocalPoint, indicator_univ, hzeroPoint houtsidePoint, hnull]
    rfl
  intro vector
  have hmember : (vector : Ambient index) ∈ closure (graph.range : Set (Ambient index)) := by
    change (vector : Ambient index) ∈ (graph.range.topologicalClosure : Set (Ambient index))
    exact vector.property
  have hequal : outsideValue vector = 0 := closure_minimal hcontains hclosed hmember
  have hzero : (outsideValue vector : SpatialPoint → ℝ) =ᵐ[volume.restrict outside] 0 := by
    rw [hequal]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict outside)
  have hlocal := ae_restrict_of_ae (s := outside)
    (Regularity.coeFn_extendL2 MeasurableSet.univ (((vector : Ambient index) i) 0))
  have hrestriction := Regularity.coeFn_restrictL2 (Ω := outside)
    (Regularity.extendL2 MeasurableSet.univ (((vector : Ambient index) i) 0))
  have hidentity : ∀ᵐ point ∂volume.restrict outside,
      (((vector : Ambient index) i) 0 : SpatialPoint → ℝ) point = 0 := by
    filter_upwards [hzero, hlocal, hrestriction] with point hzeroPoint hlocalPoint hrestrictionPoint
    change Regularity.restrictL2
      (Regularity.extendL2 MeasurableSet.univ (((vector : Ambient index) i) 0)) point = 0 at hzeroPoint
    simpa only [hrestrictionPoint, hlocalPoint, indicator_univ] using hzeroPoint
  exact (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hidentity

omit [CompleteSpace L] in
theorem compact_valueMap_from_generators
    {generator : Type*} [AddCommGroup generator] [Module ℝ generator]
    (graph : generator →ₗ[ℝ] Ambient index)
    (hweak : ∀ value i, graph value i ∈ W12 (univ : Set SpatialPoint))
    (value : Ambient index →L[ℝ] L)
    (reconstruct : index → EucL2 3 →L[ℝ] L)
    (radius : index → ℝ)
    (hsupport : ∀ i generator, ∀ᵐ point ∂volume,
      point ∉ closedBall (0 : SpatialPoint) (radius i) → graph generator i 0 point = 0)
    (hreconstruct : ∀ generator,
      value (graph generator) = ∑ i, reconstruct i
        (Regularity.extendL2 MeasurableSet.univ (graph generator i 0))) :
    IsCompactOperator (value.comp (graphClosure graph).subtypeL) :=
  compact_valueMap_on_graphClosure graph hweak value reconstruct radius
    (support_on_graphClosure graph radius hsupport)
    (reconstruction_on_graphClosure graph value reconstruct hreconstruct)

end

end JSPPenrose.FiniteChartGraph
