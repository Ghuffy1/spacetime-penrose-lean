module

public import JSPPenrose.WeakReflectionParity
public import JSPPenrose.IntrinsicBoundaryReflectedSource

/-!
Scalar reflection parity determines the parity of each genuine weak
gradient component. In particular the normal derivative of an odd
scalar has the even extension of its upper-side value.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NeumannReflection

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem weak_gradient_parity_of_signed_value
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (sign : ℝ) (hsign : sign * sign = 1)
    (function : SpatialPoint → ℝ) (gradient : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 (volume.restrict (ball base radius)))
    (hgradient : ∀ index, MemLp (gradient index) 2 (volume.restrict (ball base radius)))
    (hweak : HasWeakGradOn (ball base radius) function gradient)
    (hparity : function ∘ reflection normal =ᵐ[volume.restrict (ball base radius)]
      fun point => sign * function point) :
    ∀ index, gradient index =ᵐ[volume.restrict (ball base radius)]
      fun point => sign * reflectionSign normal index * gradient index (reflection normal point) := by
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict (ball base radius))
      (volume.restrict (ball base radius)) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpreimage] at h
  have hreflected : HasWeakGradOn (ball base radius)
      (fun point => function (reflection normal point))
      (fun index point => reflectionSign normal index * gradient index (reflection normal point)) := by
    simpa only [upstream_reflection_eq, hpreimage,
      EllipticPdes.Extension.reflectSign, reflectionSign] using
        EllipticPdes.Extension.hasWeakGradOn_comp_reflect hweak normal
  have hvalue : (fun point => sign * function (reflection normal point))
      =ᵐ[volume.restrict (ball base radius)] function := by
    filter_upwards [hparity] with point hpoint
    change function (reflection normal point) = sign * function point at hpoint
    rw [hpoint, ← mul_assoc, hsign, one_mul]
  have hscaled : HasWeakGradOn (ball base radius) function
      (fun index point => sign * reflectionSign normal index * gradient index (reflection normal point)) := by
    have h := (HasWeakGradOn.const_mul sign hreflected).congr_ae hvalue
      (fun _ => Filter.EventuallyEq.rfl)
    simpa only [mul_assoc] using h
  have hreflectedMem (index : SpatialIndex) : MemLp
      (fun point => sign * reflectionSign normal index * gradient index (reflection normal point)) 2
      (volume.restrict (ball base radius)) :=
    ((hgradient index).comp_measurePreserving hmeasure).const_mul (sign * reflectionSign normal index)
  intro index
  have hfirst : HasWeakDerivOn (ball base radius) index (hfunction.toLp function)
      ((hgradient index).toLp (gradient index)) :=
    JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp hfunction hgradient hweak index
  have hsecond : HasWeakDerivOn (ball base radius) index (hfunction.toLp function)
      ((hreflectedMem index).toLp
        (fun point => sign * reflectionSign normal index * gradient index (reflection normal point))) :=
    JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp hfunction hreflectedMem hscaled index
  have hequal := JSPPenrose.NormalFourthDerivative.weakDerivOn_unique_of_isOpen
    isOpen_ball index hfirst hsecond
  have hequalAE := congrArg (fun value : L2D (ball base radius) => (value : SpatialPoint → ℝ)) hequal
  filter_upwards [(hgradient index).coeFn_toLp, (hreflectedMem index).coeFn_toLp]
    with point hfirstPoint hsecondPoint
  rw [← hfirstPoint, ← hsecondPoint, hequalAE]

theorem weak_gradient_parity_of_odd_value
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (function : SpatialPoint → ℝ) (gradient : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 (volume.restrict (ball base radius)))
    (hgradient : ∀ index, MemLp (gradient index) 2 (volume.restrict (ball base radius)))
    (hweak : HasWeakGradOn (ball base radius) function gradient)
    (hodd : function ∘ reflection normal =ᵐ[volume.restrict (ball base radius)]
      fun point => -function point) :
    ∀ index, gradient index =ᵐ[volume.restrict (ball base radius)]
      fun point => -reflectionSign normal index * gradient index (reflection normal point) := by
  have hsigned : function ∘ reflection normal =ᵐ[volume.restrict (ball base radius)]
      fun point => (-1 : ℝ) * function point := by
    simpa only [neg_one_mul] using hodd
  simpa only [neg_one_mul] using weak_gradient_parity_of_signed_value normal base hbase radius
    (-1) (by norm_num) function gradient hfunction hgradient hweak hsigned

theorem normal_weak_derivative_even_of_odd_value
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (function : SpatialPoint → ℝ) (gradient : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 (volume.restrict (ball base radius)))
    (hgradient : ∀ index, MemLp (gradient index) 2 (volume.restrict (ball base radius)))
    (hweak : HasWeakGradOn (ball base radius) function gradient)
    (hodd : function ∘ reflection normal =ᵐ[volume.restrict (ball base radius)]
      fun point => -function point) :
    gradient normal =ᵐ[volume.restrict (ball base radius)] evenExtension normal (gradient normal) := by
  have hparity := weak_gradient_parity_of_odd_value normal base hbase radius
    function gradient hfunction hgradient hweak hodd normal
  filter_upwards [hparity] with point hpoint
  by_cases hnonnegative : 0 ≤ point normal
  · exact (signedExtension_of_nonneg normal 1 (gradient normal) hnonnegative).symm
  · rw [evenExtension, signedExtension_of_neg normal 1 _ (lt_of_not_ge hnonnegative), one_mul]
    simpa only [reflectionSign, if_pos rfl, ite_true, neg_neg, one_mul] using hpoint

theorem tangential_weak_derivative_odd_of_odd_value
    (normal tangent : SpatialIndex) (htangent : tangent ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (function : SpatialPoint → ℝ) (gradient : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 (volume.restrict (ball base radius)))
    (hgradient : ∀ index, MemLp (gradient index) 2 (volume.restrict (ball base radius)))
    (hweak : HasWeakGradOn (ball base radius) function gradient)
    (hodd : function ∘ reflection normal =ᵐ[volume.restrict (ball base radius)]
      fun point => -function point) :
    gradient tangent ∘ reflection normal =ᵐ[volume.restrict (ball base radius)]
      fun point => -gradient tangent point := by
  have hparity := weak_gradient_parity_of_odd_value normal base hbase radius
    function gradient hfunction hgradient hweak hodd tangent
  filter_upwards [hparity] with point hpoint
  have hentry : gradient tangent point = -gradient tangent (reflection normal point) := by
    simpa only [reflectionSign, if_neg htangent, neg_one_mul] using hpoint
  simpa only [Function.comp_apply, neg_neg] using
    congrArg (fun value : ℝ => -value) hentry.symm

theorem normal_weak_derivative_eq_even_of_upper
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (function : SpatialPoint → ℝ) (gradient : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 (volume.restrict (ball base radius)))
    (hgradient : ∀ index, MemLp (gradient index) 2 (volume.restrict (ball base radius)))
    (hweak : HasWeakGradOn (ball base radius) function gradient)
    (hodd : function ∘ reflection normal =ᵐ[volume.restrict (ball base radius)]
      fun point => -function point)
    (upperValue : SpatialPoint → ℝ)
    (hupper : gradient normal =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] upperValue) :
    gradient normal =ᵐ[volume.restrict (ball base radius)] evenExtension normal upperValue :=
  (normal_weak_derivative_even_of_odd_value normal base hbase radius function gradient
    hfunction hgradient hweak hodd).trans
      (evenExtension_congr_ae_on_upperHalfBall normal base hbase radius hupper)

end

end JSPPenrose.NeumannReflection
