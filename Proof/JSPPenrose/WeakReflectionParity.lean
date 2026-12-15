module

public import JSPPenrose.WeakH1EvenExtension
public import JSPPenrose.TangentialDifferentiatedWeakSolution
public import JSPPenrose.NormalFourthDerivative
public import JSPPenrose.BoundarySemilinearBootstrap

/-!
The weak gradient of an even H1 function has the coordinate reflection
parity. The result follows from measure-preserving reflection and weak
uniqueness and requires no classical derivative or boundary trace.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NeumannReflection

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

private theorem reflection_preimage_ball
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ) :
    reflection normal ⁻¹' ball base radius = ball base radius := by
  ext point
  simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]

private theorem reflection_preserves_ball_measure
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ) :
    MeasurePreserving (reflection normal) (volume.restrict (ball base radius))
      (volume.restrict (ball base radius)) := by
  have h := (reflection normal).measurePreserving.restrict_preimage
    (s := ball base radius) isOpen_ball.measurableSet
  rwa [reflection_preimage_ball normal base hbase radius] at h

/-- Reflection parity of a weak gradient is forced by the parity of its value. -/
theorem weak_gradient_parity_of_even_value
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (function : SpatialPoint → ℝ) (gradient : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 (volume.restrict (ball base radius)))
    (hgradient : ∀ index, MemLp (gradient index) 2 (volume.restrict (ball base radius)))
    (hweak : HasWeakGradOn (ball base radius) function gradient)
    (heven : function ∘ reflection normal =ᵐ[volume.restrict (ball base radius)] function) :
    ∀ index, gradient index =ᵐ[volume.restrict (ball base radius)]
      fun point => reflectionSign normal index * gradient index (reflection normal point) := by
  have hmeasure := reflection_preserves_ball_measure normal base hbase radius
  have hreflected := EllipticPdes.Extension.hasWeakGradOn_comp_reflect hweak normal
  rw [upstream_reflection_eq, reflection_preimage_ball normal base hbase radius] at hreflected
  have hreflectedValue := hreflected.congr_ae heven (fun _ => EventuallyEq.rfl)
  have hreflectedMem (index : SpatialIndex) : MemLp
      (fun point => reflectionSign normal index * gradient index (reflection normal point)) 2
      (volume.restrict (ball base radius)) :=
    ((hgradient index).comp_measurePreserving hmeasure).const_mul (reflectionSign normal index)
  intro index
  have hfirst : HasWeakDerivOn (ball base radius) index (hfunction.toLp function)
      ((hgradient index).toLp (gradient index)) :=
    JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp hfunction hgradient hweak index
  have hsecond : HasWeakDerivOn (ball base radius) index (hfunction.toLp function)
      ((hreflectedMem index).toLp
        (fun point => reflectionSign normal index * gradient index (reflection normal point))) := by
    exact JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp hfunction hreflectedMem
      (by simpa only [EllipticPdes.Extension.reflectSign, reflectionSign] using hreflectedValue) index
  have hequal := JSPPenrose.NormalFourthDerivative.weakDerivOn_unique_of_isOpen
    isOpen_ball index hfirst hsecond
  have hequalAE := congrArg (fun value : L2D (ball base radius) => (value : SpatialPoint → ℝ)) hequal
  filter_upwards [(hgradient index).coeFn_toLp, (hreflectedMem index).coeFn_toLp]
    with point hfirstPoint hsecondPoint
  rw [← hfirstPoint, ← hsecondPoint, hequalAE]

/-- A tangential derivative of an even H1 function has an even representative. -/
theorem weak_tangential_derivative_even_representative
    (normal tangent : SpatialIndex) (htangent : tangent ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (function : SpatialPoint → ℝ) (gradient : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 (volume.restrict (ball base radius)))
    (hgradient : ∀ index, MemLp (gradient index) 2 (volume.restrict (ball base radius)))
    (hweak : HasWeakGradOn (ball base radius) function gradient)
    (heven : function ∘ reflection normal =ᵐ[volume.restrict (ball base radius)] function) :
    gradient tangent =ᵐ[volume.restrict (ball base radius)]
      evenExtension normal (gradient tangent) := by
  have hparity := weak_gradient_parity_of_even_value normal base hbase radius function gradient
    hfunction hgradient hweak heven tangent
  filter_upwards [hparity] with point hpoint
  by_cases hpositive : 0 ≤ point normal
  · rw [evenExtension, signedExtension_of_nonneg normal 1 _ hpositive]
  · rw [evenExtension, signedExtension_of_neg normal 1 _ (lt_of_not_ge hpositive), one_mul]
    simpa only [reflectionSign, ite_eq_right htangent, one_mul] using hpoint

end

end JSPPenrose.NeumannReflection
