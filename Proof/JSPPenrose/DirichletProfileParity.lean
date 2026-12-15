module

public import JSPPenrose.DirichletProfileWeakHessian
public import JSPPenrose.EvenRepresentativeGradient
public import JSPPenrose.SignedWeakReflectionParity
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The actual gradient and weak Hessian retain the odd scalar's reflection parity. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

namespace JSPPenrose.NeumannReflection

theorem gradient_reflection_of_signed_C1
    {dimension : ℕ} (normal : Fin dimension) (base : CoordinateSpace dimension)
    (hbase : base normal = 0) (radius sign : ℝ)
    (function : CoordinateSpace dimension → ℝ)
    (hC1 : ContDiffOn ℝ 1 function (ball base radius))
    (hparity : EqOn (function ∘ reflection normal)
      (fun point => sign * function point) (ball base radius))
    {point : CoordinateSpace dimension} (hpoint : point ∈ ball base radius) :
    gradient function (reflection normal point) =
      sign • reflection normal (gradient function point) := by
  have hreflected : reflection normal point ∈ ball base radius := by
    simpa only [mem_ball, reflection_dist_center normal base hbase] using hpoint
  have hdiff : DifferentiableAt ℝ function point :=
    ((hC1 point hpoint).contDiffAt (isOpen_ball.mem_nhds hpoint)).differentiableAt (by simp)
  have houter : HasFDerivAt function
      (fderiv ℝ function (reflection normal point)) (reflection normal point) :=
    ((hC1 (reflection normal point) hreflected).contDiffAt
      (isOpen_ball.mem_nhds hreflected)).differentiableAt (by simp) |>.hasFDerivAt
  have hchain := houter.comp point (reflection normal).toContinuousLinearEquiv.hasFDerivAt
  have hgerm : function ∘ reflection normal =ᶠ[𝓝 point] fun other => sign * function other := by
    filter_upwards [isOpen_ball.mem_nhds hpoint] with other hother
    exact hparity hother
  have hderivative := hchain.fderiv.symm.trans hgerm.fderiv_eq
  rw [fderiv_const_mul hdiff sign] at hderivative
  have hevaluation (vector : CoordinateSpace dimension) :
      fderiv ℝ function (reflection normal point) vector =
        sign * fderiv ℝ function point (reflection normal vector) := by
    have h := congrArg (fun derivative : CoordinateSpace dimension →L[ℝ] ℝ =>
      derivative (reflection normal vector)) hderivative
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, reflection_involutive,
      ContinuousLinearMap.smul_apply, smul_eq_mul] using h
  apply ext_inner_left ℝ
  intro vector
  calc
    inner ℝ vector (gradient function (reflection normal point)) =
        fderiv ℝ function (reflection normal point) vector :=
      EllipticPdes.inner_gradient_right function (reflection normal point) vector
    _ = sign * fderiv ℝ function point (reflection normal vector) := hevaluation vector
    _ = sign * inner ℝ (reflection normal vector) (gradient function point) := by
      rw [EllipticPdes.inner_gradient_right]
    _ = sign * inner ℝ vector (reflection normal (gradient function point)) := by
      congr 1
      simpa only [reflection_involutive] using
        (reflection normal).inner_map_map vector (reflection normal (gradient function point))
    _ = inner ℝ vector (sign • reflection normal (gradient function point)) :=
      by rw [inner_smul_right]

theorem tangential_partial_odd_of_C1
    (normal tangent : SpatialIndex) (htangent : tangent ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (function : SpatialPoint → ℝ) (hC1 : ContDiffOn ℝ 1 function (ball base radius))
    (hodd : ∀ point ∈ ball base radius, function (reflection normal point) = -function point) :
    EqOn ((partialD tangent function) ∘ reflection normal)
      (fun point => -partialD tangent function point) (ball base radius) := by
  intro point hpoint
  have hgradient := gradient_reflection_of_signed_C1 normal base hbase radius (-1) function
    hC1 (fun other hother => by simpa only [Function.comp_apply, neg_one_mul] using hodd other hother)
    hpoint
  have hcomponent := congrArg (fun vector : SpatialPoint => vector tangent) hgradient
  simpa only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, reflection_apply,
    reflectionSign, if_neg htangent, one_mul, neg_one_mul, gradient_coordinate_apply,
    JSPPenrose.partialDerivative, spatialDirection, partialD] using hcomponent

end JSPPenrose.NeumannReflection

namespace JSPPenrose.CoupledWarp.DirichletProfileC1Witness

open NeumannReflection

variable {normal : SpatialIndex} {base : SpatialPoint} {outerRadius radius : ℝ}
  {scale : ℝ} {hscale : 0 < scale} {matrix : TensorField}
  {density prescribed : SpatialPoint → ℝ} {viscosity : ℝ}
  {graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal)} {sourceBound : ℝ}

theorem gradient_reflection
    (witness : DirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed viscosity graph sourceBound)
    (hbase : base normal = 0) {point : SpatialPoint} (hpoint : point ∈ ball base (radius / 8)) :
    gradient witness.representative point =
      -reflection normal (gradient witness.representative (reflection normal point)) := by
  have hreflected : reflection normal point ∈ ball base (radius / 8) := by
    simpa only [mem_ball, reflection_dist_center normal base hbase] using hpoint
  have h := gradient_reflection_of_signed_C1 normal base hbase (radius / 8) (-1)
    witness.representative witness.representative_C1
    (fun other hother => by
      simpa only [Function.comp_apply, neg_one_mul] using witness.representative_odd other hother)
    hreflected
  simpa only [reflection_involutive, neg_one_smul] using h

theorem exists_weak_hessian_with_parity
    (witness : DirichletProfileC1Witness normal base outerRadius radius scale hscale
      matrix density prescribed viscosity graph sourceBound)
    (hbase : base normal = 0) (innerRadius : ℝ)
    (hinner : 0 < innerRadius) (hradii : innerRadius < radius / 8) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball base innerRadius),
      (∀ row, HasWeakGradOn (ball base innerRadius) (partialD row witness.representative)
        (fun direction => hessian row direction)) ∧
      (∀ row, MemLp (partialD row witness.representative) 2
        (volume.restrict (ball base innerRadius))) ∧
      (∀ row direction, MemLp (hessian row direction : SpatialPoint → ℝ) 2
        (volume.restrict (ball base innerRadius))) ∧
      (∀ tangent, tangent ≠ normal → ∀ direction,
        (hessian tangent direction : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball base innerRadius)] fun point =>
            -reflectionSign normal direction * hessian tangent direction (reflection normal point)) ∧
      ∀ tangent, tangent ≠ normal →
        (fun point => WithLp.toLp 2 (fun direction => hessian tangent direction point))
          =ᵐ[volume.restrict (ball base innerRadius)] fun point =>
            -reflection normal (WithLp.toLp 2
              (fun direction => hessian tangent direction (reflection normal point))) := by
  obtain ⟨hessian, hweak, hpartial, hhessian⟩ := witness.exists_weak_hessian innerRadius hinner hradii
  have hparity (tangent : SpatialIndex) (htangent : tangent ≠ normal) :
      ∀ direction, (hessian tangent direction : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base innerRadius)] fun point =>
          -reflectionSign normal direction * hessian tangent direction (reflection normal point) := by
    have hodd : (partialD tangent witness.representative) ∘ reflection normal
        =ᵐ[volume.restrict (ball base innerRadius)] fun point =>
          -partialD tangent witness.representative point := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
      exact tangential_partial_odd_of_C1 normal tangent htangent base hbase (radius / 8)
        witness.representative witness.representative_C1 witness.representative_odd
        ((ball_subset_ball hradii.le) hpoint)
    exact weak_gradient_parity_of_odd_value normal base hbase innerRadius
      (partialD tangent witness.representative) (fun direction => hessian tangent direction)
      (hpartial tangent) (hhessian tangent) (hweak tangent) hodd
  refine ⟨hessian, hweak, hpartial, hhessian, hparity, ?_⟩
  intro tangent htangent
  filter_upwards [ae_all_iff.mpr (hparity tangent htangent)] with point hpoint
  apply PiLp.ext
  intro direction
  simpa only [PiLp.toLp_apply, PiLp.neg_apply, reflection_apply, neg_mul] using hpoint direction

end JSPPenrose.CoupledWarp.DirichletProfileC1Witness

end
