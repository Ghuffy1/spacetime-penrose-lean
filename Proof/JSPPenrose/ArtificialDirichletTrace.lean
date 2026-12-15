module

public import JSPPenrose.ArtificialDirichletWeakSolution
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
A continuous representative of the actual odd extension has pointwise
odd parity and zero flat-face value. A continuous upper representative
of the same class has that boundary value as well.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

theorem continuous_representative_odd
    (normal : SpatialIndex) (radius : ℝ)
    (function representative : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn representative (ball (0 : SpatialPoint) radius))
    (hrepresentative : representative =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
      oddScalar normal function) :
    ∀ point ∈ ball (0 : SpatialPoint) radius,
      representative (reflection normal point) = -representative point := by
  have hpreimage : reflection normal ⁻¹' ball (0 : SpatialPoint) radius =
      ball (0 : SpatialPoint) radius := by
    ext point
    simp only [mem_preimage, mem_ball, dist_zero_right, (reflection normal).norm_map]
  have hmeasure : MeasurePreserving (reflection normal)
      (volume.restrict (ball (0 : SpatialPoint) radius))
      (volume.restrict (ball (0 : SpatialPoint) radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball (0 : SpatialPoint) radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hparity : (representative ∘ reflection normal)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] fun point => -representative point := by
    filter_upwards [hrepresentative, hmeasure.quasiMeasurePreserving.ae_eq_comp hrepresentative]
      with point hpoint hreflected
    change representative (reflection normal point) =
      oddScalar normal function (reflection normal point) at hreflected
    change representative (reflection normal point) = -representative point
    rw [hreflected, hpoint]
    exact oddScalar_reflection normal function point
  have hreflection : MapsTo (reflection normal) (ball (0 : SpatialPoint) radius)
      (ball (0 : SpatialPoint) radius) := by
    intro point hpoint
    simpa only [mem_ball, dist_zero_right, (reflection normal).norm_map] using hpoint
  exact Measure.eqOn_open_of_ae_eq hparity isOpen_ball
    (hcontinuous.comp (reflection normal).continuous.continuousOn hreflection) hcontinuous.neg

theorem continuous_representative_zero_on_face
    (normal : SpatialIndex) (radius : ℝ)
    (function representative : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn representative (ball (0 : SpatialPoint) radius))
    (hrepresentative : representative =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
      oddScalar normal function)
    {point : SpatialPoint} (hpoint : point ∈ ball (0 : SpatialPoint) radius)
    (hface : point normal = 0) : representative point = 0 := by
  have hreflect : reflection normal point = point := by
    ext direction
    rw [reflection_apply, reflectionSign]
    by_cases hdirection : direction = normal
    · subst direction
      simp only [if_pos rfl, hface, mul_zero]
    · simp only [if_neg hdirection, one_mul]
  have hparity := continuous_representative_odd normal radius function representative
    hcontinuous hrepresentative point hpoint
  rw [hreflect] at hparity
  linarith

theorem upper_continuous_representative_agrees_on_face
    (normal : SpatialIndex) (radius : ℝ)
    (function representative upperRepresentative : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn representative (ball (0 : SpatialPoint) radius))
    (hrepresentative : representative =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
      oddScalar normal function)
    (hupperContinuous : ContinuousOn upperRepresentative
      (ball (0 : SpatialPoint) radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hupperRepresentative : upperRepresentative
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal)] oddScalar normal function) :
    EqOn upperRepresentative representative
      (ball (0 : SpatialPoint) radius ∩ {point : SpatialPoint | 0 ≤ point normal}) ∧
    ∀ point ∈ ball (0 : SpatialPoint) radius, point normal = 0 → upperRepresentative point = 0 := by
  let upper := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
  let upperClosure := ball (0 : SpatialPoint) radius ∩ {point : SpatialPoint | 0 ≤ point normal}
  have hsubset : upper ⊆ upperClosure := by
    intro point hpoint
    refine ⟨hpoint.1, ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  have hopen : IsOpen upper := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous)
  have hrepresentativeUpper : representative =ᵐ[volume.restrict upper]
      oddScalar normal function :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hrepresentative
  have hequal : EqOn upperRepresentative representative upper :=
    Measure.eqOn_open_of_ae_eq
      (Filter.EventuallyEq.trans hupperRepresentative hrepresentativeUpper.symm)
      hopen (hupperContinuous.mono hsubset) (hcontinuous.mono inter_subset_left)
  have hclosure : upperClosure ⊆ closure upper := by
    intro point hpoint
    have hhalf : point ∈ closure (upperHalfSpace normal) := by
      simpa only [upperHalfSpace, closure_open_halfSpace, mem_setOf_eq] using hpoint.2
    exact isOpen_ball.inter_closure ⟨hpoint.1, hhalf⟩
  have hequalClosure : EqOn upperRepresentative representative upperClosure :=
    hequal.of_subset_closure hupperContinuous (hcontinuous.mono inter_subset_left) hsubset hclosure
  refine ⟨hequalClosure, ?_⟩
  intro point hpoint hface
  rw [hequalClosure ⟨hpoint, hface.ge⟩]
  exact continuous_representative_zero_on_face normal radius function representative
    hcontinuous hrepresentative hpoint hface

theorem upper_representative_of_odd_graph_zero_on_face
    (normal : SpatialIndex) (radius : ℝ)
    (graph : H1amb (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (representative upperRepresentative : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn representative (ball (0 : SpatialPoint) radius))
    (hrepresentative : representative =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
      oddScalar normal
        (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) (graph 0)))
    (hupperContinuous : ContinuousOn upperRepresentative
      (ball (0 : SpatialPoint) radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hupperRepresentative : upperRepresentative
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal)] (graph 0)) :
    ∀ point ∈ ball (0 : SpatialPoint) radius,
      point normal = 0 → upperRepresentative point = 0 := by
  let region := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
  let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hodd := oddScalar_zeroExtension_ae_on_upper hregion normal
    (fun _ hpoint => hpoint.2) (graph 0)
  exact (upper_continuous_representative_agrees_on_face normal radius
    (extendL2 hregion (graph 0)) representative upperRepresentative hcontinuous hrepresentative
    hupperContinuous (hupperRepresentative.trans hodd.symm)).2

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
