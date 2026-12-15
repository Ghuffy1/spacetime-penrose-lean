module

public import JSPPenrose.ArtificialDirichletTrace
public import JSPPenrose.BoundaryLinearH2Base
public import JSPPenrose.ScalarHalfBallH4C2

/-!
The full reflected equation supplies a continuous representative through
interior H2. Its actual odd parity gives zero face values. Upper H4 then
upgrades this same representative to C2 on smaller closed half-balls.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

theorem exists_continuous_odd_representative_of_local_solution
    (normal : SpatialIndex) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) solution source)
    (oddValue : SpatialPoint → ℝ)
    (hodd : (solution 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)] oddScalar normal oddValue) :
    ∃ representative : SpatialPoint → ℝ,
      ContinuousOn representative (ball (0 : SpatialPoint) radius) ∧
      (representative =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
        (solution 0 : SpatialPoint → ℝ)) ∧
      ∀ point ∈ ball (0 : SpatialPoint) radius, point normal = 0 → representative point = 0 := by
  let middleRadius := (radius + outerRadius) / 2
  have hradiusMiddle : radius < middleRadius := by dsimp only [middleRadius]; linarith
  have hmiddleOuter : middleRadius < outerRadius := by dsimp only [middleRadius]; linarith
  obtain ⟨_hessian, _hhessian, _hrestricted, ⟨derivatives⟩⟩ :=
    BoundaryHigherRegularity.exists_inner_ball_H2 operator hoperator 0 hmiddleOuter
      solution source hsolution
  let scalar := BoundaryHigherRegularity.restrictBall (0 : SpatialPoint) outerRadius middleRadius (solution 0)
  let first : SpatialIndex → SpatialPoint → ℝ := fun direction => derivatives.D [direction]
  let second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ :=
    fun first second => derivatives.D [second, first]
  have hweak : HasWeakGradOn (ball (0 : SpatialPoint) middleRadius) scalar first := by
    intro test htest hsupport hsubset direction
    exact derivatives.hasWeakDerivOn_D_singleton direction test htest hsupport hsubset
  have hweakFirst (direction : SpatialIndex) :
      HasWeakGradOn (ball (0 : SpatialPoint) middleRadius) (first direction) (second direction) := by
    intro test htest hsupport hsubset secondDirection
    exact derivatives.D_step secondDirection [direction] (by simp) test htest hsupport hsubset
  obtain ⟨representative, hrepresentative, constant, hholder⟩ :=
    exists_holder_representative_of_L2_second_weak_derivatives (0 : SpatialPoint)
      hradius hradiusMiddle scalar first second hweak hweakFirst (Lp.memLp scalar)
      (fun direction => Lp.memLp (derivatives.D [direction]))
      (fun first second => Lp.memLp (derivatives.D [second, first]))
  have hcontinuous : ContinuousOn representative (ball (0 : SpatialPoint) radius) :=
    hholder.continuousOn (by norm_num)
  have hscalar : (scalar : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] (solution 0 : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradiusMiddle.le)
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        (ball_subset_ball hmiddleOuter.le) (solution 0))
  have hvalue := hrepresentative.trans hscalar
  refine ⟨representative, hcontinuous, hvalue, ?_⟩
  intro point hpoint hface
  exact continuous_representative_zero_on_face normal radius oddValue representative hcontinuous
    (hvalue.trans (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii.le) hodd)) hpoint hface

theorem exists_C2_zero_representative_of_odd_solution_and_upper_H4
    (normal : SpatialIndex) {radius regularityRadius outerRadius : ℝ}
    (hradius : 0 < radius) (hregularity : radius < regularityRadius)
    (houter : regularityRadius < outerRadius)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) solution source)
    (oddValue : SpatialPoint → ℝ)
    (hodd : (solution 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)] oddScalar normal oddValue)
    (upperValue : L2D (openUpperHalfBall normal (0 : SpatialPoint) regularityRadius))
    (hfour : HasIteratedWeakDerivOn (openUpperHalfBall normal (0 : SpatialPoint) regularityRadius) 4 upperValue)
    (hupperValue : (upperValue : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal (0 : SpatialPoint) regularityRadius)]
        (solution 0 : SpatialPoint → ℝ)) :
    ∃ representative : SpatialPoint → ℝ,
      ContinuousOn representative (ball (0 : SpatialPoint) regularityRadius) ∧
      (representative =ᵐ[volume.restrict (ball (0 : SpatialPoint) regularityRadius)]
        (solution 0 : SpatialPoint → ℝ)) ∧
      ContDiffOn ℝ 2 representative (closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal) ∧
      (∀ point ∈ ball (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal,
        ContDiffWithinAt ℝ 2 representative (closedUpperHalfSpace normal) point) ∧
      ∀ point ∈ closedBall (0 : SpatialPoint) radius, point normal = 0 → representative point = 0 := by
  let representativeRadius := (regularityRadius + outerRadius) / 2
  have hregularityPositive : 0 < regularityRadius := hradius.trans hregularity
  have hregularityRepresentative : regularityRadius < representativeRadius := by
    dsimp only [representativeRadius]
    linarith
  have hrepresentativeOuter : representativeRadius < outerRadius := by
    dsimp only [representativeRadius]
    linarith
  have hrepresentativePositive : 0 < representativeRadius :=
    hregularityPositive.trans hregularityRepresentative
  obtain ⟨representative, hcontinuous, hrepresentative, hzero⟩ :=
    exists_continuous_odd_representative_of_local_solution normal
      hrepresentativePositive hrepresentativeOuter operator hoperator solution source hsolution oddValue hodd
  have hclosedContinuous : ContinuousOn representative
      (closedBall (0 : SpatialPoint) regularityRadius ∩ closedUpperHalfSpace normal) :=
    hcontinuous.mono (inter_subset_left.trans (closedBall_subset_ball hregularityRepresentative))
  have hrepresentativeRestricted : representative
      =ᵐ[volume.restrict (openUpperHalfBall normal (0 : SpatialPoint) regularityRadius)]
        (solution 0 : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left.trans (ball_subset_ball hregularityRepresentative.le)) hrepresentative
  have hrepresentativeUpper : (upperValue : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal (0 : SpatialPoint) regularityRadius)] representative :=
    Filter.EventuallyEq.trans hupperValue (Filter.EventuallyEq.symm hrepresentativeRestricted)
  refine ⟨representative, hcontinuous.mono (ball_subset_ball hregularityRepresentative.le),
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hregularityRepresentative.le) hrepresentative,
    ?_, ?_, ?_⟩
  · exact contDiffOn_two_of_halfBall_hasIteratedWeakDerivOn_four normal 0 (by simp)
      hradius hregularity upperValue hfour Subset.rfl representative hclosedContinuous hrepresentativeUpper
  · intro point hpoint
    exact contDiffWithinAt_two_of_halfBall_hasIteratedWeakDerivOn_four normal 0 (by simp)
      hradius hregularity upperValue hfour Subset.rfl representative hclosedContinuous hrepresentativeUpper hpoint
  · intro point hpoint hface
    exact hzero point (closedBall_subset_ball (hregularity.trans hregularityRepresentative) hpoint) hface

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
