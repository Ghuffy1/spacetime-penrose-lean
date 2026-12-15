module

public import JSPPenrose.WarpedGraphPulledCalculus

/-!
The Gauss identity for the actual variable-lapse graph metric follows from
its explicit frame decomposition and the curvature of the pulled connection.
-/

@[expose] public section

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WarpedGraph

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

private def pairLeft (base : TensorField) (point : SpatialPoint)
    (second : Option SpatialIndex → ℝ) : (Option SpatialIndex → ℝ) →ₗ[ℝ] ℝ where
  toFun first := liftedPair base point first second
  map_add' first third := by
    simp only [liftedPair, Pi.add_apply, dotProduct, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' scalar first := by
    simp only [liftedPair, Pi.smul_apply, dotProduct, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]
    ring

private theorem liftedPair_symmetric (base : TensorField) (point : SpatialPoint)
    (hsymmetric : (base point).IsSymm) (first second : Option SpatialIndex → ℝ) :
    liftedPair base point first second = liftedPair base point second first := by
  unfold liftedPair
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsymmetric.eq]
  rw [dotProduct_comm]
  ring

private def pairRight (base : TensorField) (point : SpatialPoint)
    (first : Option SpatialIndex → ℝ) : (Option SpatialIndex → ℝ) →ₗ[ℝ] ℝ where
  toFun second := liftedPair base point first second
  map_add' second third := by
    simp only [liftedPair, Pi.add_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' scalar second := by
    simp only [liftedPair, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, RingHom.id_apply,
      mul_left_comm _ scalar, ← Finset.mul_sum]
    ring

private theorem pairLeft_apply (base : TensorField) (point : SpatialPoint)
    (v w : Option SpatialIndex → ℝ) :
    pairLeft base point v w = liftedPair base point w v := rfl

private theorem pairRight_apply (base : TensorField) (point : SpatialPoint)
    (v w : Option SpatialIndex → ℝ) :
    pairRight base point v w = liftedPair base point v w := rfl

private theorem graphPair_normal_left
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (index : SpatialIndex) :
    liftedPair base point (graphNormal base lapse function point)
      (graphTangent lapse function point index) = 0 := by
  rw [liftedPair_symmetric base point hpositive.isHermitian.isSymm]
  exact liftedPair_graphTangent_normal base lapse function hpositive index

private theorem frame_pair
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (first second : SpatialIndex → ℝ) (normalFirst normalSecond : ℝ) :
    liftedPair base point
        ((∑ index, first index • graphTangent lapse function point index) +
          normalFirst • graphNormal base lapse function point)
        ((∑ index, second index • graphTangent lapse function point index) +
          normalSecond • graphNormal base lapse function point) =
      (∑ firstIndex, ∑ secondIndex, first firstIndex * second secondIndex *
        metric base lapse function point firstIndex secondIndex) + normalFirst * normalSecond := by
  change pairLeft base point _ _ = _
  simp only [map_add, map_sum, map_smul, smul_eq_mul, pairLeft_apply]
  have hfirst (index : SpatialIndex) :
      liftedPair base point (graphTangent lapse function point index)
          ((∑ other, second other • graphTangent lapse function point other) +
            normalSecond • graphNormal base lapse function point) =
        ∑ other, second other * metric base lapse function point index other := by
    change pairRight base point _ _ = _
    simp only [map_add, map_sum, map_smul, pairRight_apply, liftedPair_graphTangent, liftedPair_graphTangent_normal _ _ _ hpositive,
      smul_eq_mul, mul_zero, add_zero]
  have hnormal : liftedPair base point (graphNormal base lapse function point)
          ((∑ other, second other • graphTangent lapse function point other) +
            normalSecond • graphNormal base lapse function point) = normalSecond := by
    change pairRight base point _ _ = _
    simp only [map_add, map_sum, map_smul, pairRight_apply, graphPair_normal_left _ _ _ hpositive,
      liftedPair_graphNormal_self _ _ _ hpositive, mul_zero, Finset.sum_const_zero,
      zero_add, mul_one, smul_eq_mul]
  simp only [hfirst, hnormal, Finset.mul_sum]
  apply congrArg (fun value : ℝ => value + normalFirst * normalSecond)
  apply Finset.sum_congr rfl
  intro firstIndex _
  apply Finset.sum_congr rfl
  intro secondIndex _
  ring

private theorem tangent_sum (lapse function : SpatialPoint → ℝ) (point : SpatialPoint)
    (coefficient : SpatialIndex → ℝ) :
    (fun slot => ∑ output, coefficient output * graphTangent lapse function point output slot) =
      ∑ output, coefficient output • graphTangent lapse function point output := by
  funext slot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem derivative_pair_graphTangent
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hbase : ContDiffAt ℝ 1 base point)
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (direction index test : SpatialIndex) :
    liftedPair base point
        (pulledDerivative base lapse function (fun other => graphTangent lapse function other index) point direction)
        (graphTangent lapse function point test) =
      ∑ output, coordinateChristoffel (metric base lapse function) point output direction index *
        metric base lapse function point output test := by
  rw [pulledDerivative_graphTangent base lapse function hpositive hbase hlapse hfunction]
  rw [tangent_sum]
  change pairLeft base point _ _ = _
  simp only [map_add, map_sum, map_smul, pairLeft_apply, liftedPair_graphTangent, graphPair_normal_left _ _ _ hpositive,
    smul_eq_mul, mul_zero, add_zero]

private theorem derivative_pair_derivative
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hbase : ContDiffAt ℝ 1 base point)
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (first second index test : SpatialIndex) :
    liftedPair base point
        (pulledDerivative base lapse function (fun other => graphTangent lapse function other index) point second)
        (pulledDerivative base lapse function (fun other => graphTangent lapse function other test) point first) =
      (∑ row, ∑ column,
        coordinateChristoffel (metric base lapse function) point row second index *
          coordinateChristoffel (metric base lapse function) point column first test *
          metric base lapse function point row column) +
        gaussForm base lapse function point second index * gaussForm base lapse function point first test := by
  rw [pulledDerivative_graphTangent base lapse function hpositive hbase hlapse hfunction,
    pulledDerivative_graphTangent base lapse function hpositive hbase hlapse hfunction]
  rw [tangent_sum, tangent_sum]
  exact frame_pair base lapse function hpositive
      (fun output => coordinateChristoffel (metric base lapse function) point output second index)
      (fun output => coordinateChristoffel (metric base lapse function) point output first test)
      (gaussForm base lapse function point second index) (gaussForm base lapse function point first test)

private theorem tangent_regular (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hlapse : ContDiffAt ℝ 2 lapse point) (hfunction : ContDiffAt ℝ 3 function point)
    (index : SpatialIndex) (slot : Option SpatialIndex) :
    ContDiffAt ℝ 2 (fun other => graphTangent lapse function other index slot) point := by
  cases slot with
  | none => exact hlapse.mul ((hfunction.fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiffAt_const (c := spatialDirection index)))
  | some row => exact contDiffAt_const

private theorem tangent_derivative_regular
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 2 base point) (hlapse : ContDiffAt ℝ 2 lapse point)
    (hfunction : ContDiffAt ℝ 3 function point) (hpositive : (base point).PosDef)
    (direction index : SpatialIndex) (slot : Option SpatialIndex) :
    DifferentiableAt ℝ
      (fun other => pulledDerivative base lapse function
        (fun x => graphTangent lapse function x index) other direction slot) point := by
  have hconnection (output input : Option SpatialIndex) : ContDiffAt ℝ 1
      (fun other => pulledConnection base lapse function other direction output input) point := by
    have hpartial (i : SpatialIndex) : ContDiffAt ℝ 1 (partialDerivative i function) point :=
      (hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := spatialDirection i))
    cases output with
    | none =>
        cases input with
        | none => exact contDiffAt_const
        | some i =>
            exact (hpartial direction).mul ((hlapse.fderiv_right (m := 1) (by norm_num)).clm_apply
              (contDiffAt_const (c := spatialDirection i)))
    | some row =>
        cases input with
        | none =>
            exact (hpartial direction).neg.mul (contDiffAt_pi.mp (contDiffAt_coordinateGradient_order 1
              (hbase.of_le (by norm_num)) hlapse hpositive.det_pos.ne') row)
        | some i =>
            exact contDiffAt_coordinateChristoffel_order 1 hbase hpositive.det_pos.ne' row direction i
  have hcomponent := tangent_regular lapse function hlapse hfunction index slot
  have hpartial : ContDiffAt ℝ 1
      (fun other => partialDerivative direction (fun x => graphTangent lapse function x index slot) other) point :=
    (hcomponent.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := spatialDirection direction))
  have hsum : ContDiffAt ℝ 1
      (fun other => ∑ input, pulledConnection base lapse function other direction slot input *
        graphTangent lapse function other index input) point :=
    ContDiffAt.sum (fun input _ => (hconnection slot input).mul
      ((tangent_regular lapse function hlapse hfunction index input).of_le (by norm_num)))
  exact (hpartial.add hsum).differentiableAt one_ne_zero

private theorem metric_symmetric_field
    (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row)) (row column : SpatialIndex) :
    (fun other => metric base lapse function other row column) =
      (fun other => metric base lapse function other column row) := by
  funext other
  simp only [metric, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [congrFun (hsymmetric row column) other]
  ring

private theorem differentiated_connection_pair
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {region : Set SpatialPoint}
    (hregion : IsOpen region) {point : SpatialPoint} (hpoint : point ∈ region)
    (hpositive : ∀ other ∈ region, (base other).PosDef)
    (hbase : ∀ other ∈ region, ContDiffAt ℝ 2 base other)
    (hlapse : ∀ other ∈ region, ContDiffAt ℝ 2 lapse other)
    (hfunction : ∀ other ∈ region, ContDiffAt ℝ 3 function other)
    (first second index test : SpatialIndex) :
    partialDerivative first
        (fun other => liftedPair base other
          (pulledDerivative base lapse function (fun x => graphTangent lapse function x index) other second)
          (graphTangent lapse function other test)) point =
      ∑ output, (
        partialDerivative first
            (fun other => coordinateChristoffel (metric base lapse function) other output second index) point *
          metric base lapse function point output test +
        coordinateChristoffel (metric base lapse function) point output second index *
          partialDerivative first (fun other => metric base lapse function other output test) point) := by
  have hidentity :
      (fun other => liftedPair base other
        (pulledDerivative base lapse function (fun x => graphTangent lapse function x index) other second)
        (graphTangent lapse function other test)) =ᶠ[𝓝 point]
      (fun other => ∑ output, coordinateChristoffel (metric base lapse function) other output second index *
        metric base lapse function other output test) := by
    filter_upwards [hregion.mem_nhds hpoint] with other hother
    exact derivative_pair_graphTangent base lapse function (hpositive other hother)
      ((hbase other hother).of_le (by norm_num)) ((hlapse other hother).of_le (by norm_num))
      ((hfunction other hother).of_le (by norm_num)) second index test
  have hmetric := metric_contDiffAt_order 2 base lapse function
    (hbase point hpoint) (hlapse point hpoint) (hfunction point hpoint)
  have hchristoffel (output : SpatialIndex) :=
    (contDiffAt_coordinateChristoffel_order 1 hmetric
      (metric_posDef base lapse function (hpositive point hpoint)).det_pos.ne'
      output second index).differentiableAt one_ne_zero
  have hentry (output : SpatialIndex) :=
    (contDiffAt_pi.mp (contDiffAt_pi.mp hmetric output) test).differentiableAt (by norm_num)
  have hderivative := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection first))
    hidentity.fderiv_eq
  change partialDerivative first _ point = partialDerivative first _ point at hderivative
  rw [hderivative, partialDerivative_sum (f := fun output other =>
    coordinateChristoffel (metric base lapse function) other output second index *
      metric base lapse function other output test) Finset.univ
        (fun output _ => (hchristoffel output).mul (hentry output)) first]
  simp_rw [partialDerivative_mul (hchristoffel _) (hentry _)]


theorem gauss_equation
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {region : Set SpatialPoint}
    (hregion : IsOpen region) {point : SpatialPoint} (hpoint : point ∈ region)
    (hpositive : ∀ other ∈ region, (base other).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hbase : ∀ other ∈ region, ContDiffAt ℝ 2 base other)
    (hlapse : ∀ other ∈ region, ContDiffAt ℝ 2 lapse other)
    (hfunction : ∀ other ∈ region, ContDiffAt ℝ 3 function other)
    (first second index test : SpatialIndex) :
    (∑ output, metric base lapse function point output test *
      coordinateRiemannComponent (metric base lapse function) point output first second index) =
      liftedPair base point
          (pulledCurvature base lapse function point first second *ᵥ graphTangent lapse function point index)
          (graphTangent lapse function point test) +
        gaussForm base lapse function point second index * gaussForm base lapse function point first test -
        gaussForm base lapse function point first index * gaussForm base lapse function point second test := by
  let graph := fun other index => graphTangent lapse function other index
  let derivative := fun direction index other => pulledDerivative base lapse function
    (fun x => graph x index) other direction
  let q := metric base lapse function
  let gamma := fun output first second => coordinateChristoffel q point output first second
  have hb := hbase point hpoint
  have hl := hlapse point hpoint
  have hf := hfunction point hpoint
  have hp := hpositive point hpoint
  have hleibniz (outer inner : SpatialIndex) := liftedPair_derivative base lapse function
    (derivative inner index) (fun x => graph x test) (hb.of_le (by norm_num)) hp hsymmetric
    (tangent_derivative_regular base lapse function hb hl hf hp inner index)
    (fun slot => (tangent_regular lapse function hl hf test slot).differentiableAt (by norm_num)) outer
  have hfirstDerivative := differentiated_connection_pair base lapse function hregion hpoint
    hpositive hbase hlapse hfunction first second index test
  have hsecondDerivative := differentiated_connection_pair base lapse function hregion hpoint
    hpositive hbase hlapse hfunction second first index test
  have hfirstCross := derivative_pair_derivative base lapse function hp (hb.of_le (by norm_num))
    (hl.of_le (by norm_num)) (hf.of_le (by norm_num)) first second index test
  have hsecondCross := derivative_pair_derivative base lapse function hp (hb.of_le (by norm_num))
    (hl.of_le (by norm_num)) (hf.of_le (by norm_num)) second first index test
  have hcommutator := congrArg
    (fun vector => pairLeft base point (graph point test) vector)
      (pulledDerivative_graphTangent_commutator base lapse function hb hl hf hp first second index)
  rw [map_sub] at hcommutator
  change liftedPair base point (pulledDerivative base lapse function (derivative second index) point first)
        (graph point test) -
      liftedPair base point (pulledDerivative base lapse function (derivative first index) point second)
        (graph point test) = _ at hcommutator
  have hmetricDerivative (direction row column : SpatialIndex) :
      partialDerivative direction (fun other => q other row column) point =
        (∑ output, gamma output direction row * q point output column) +
          ∑ output, q point row output * gamma output direction column := by
    have h := congrArg (fun tensor : CovariantTensor => tensor row column)
      (tensorPartialDerivative_metric_compatibility q (metric_posDef base lapse function hp)
        (metric_symmetric_field base lapse function hsymmetric) direction)
    simpa only [tensorPartialDerivative, coordinateConnectionMatrix, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, q, gamma] using h
  have hquadratic (outer inner : SpatialIndex) :
      (∑ output, gamma output inner index *
        partialDerivative outer (fun other => q other output test) point) -
      (∑ row, ∑ column, gamma row inner index * gamma column outer test * q point row column) =
      ∑ output, q point output test * ∑ contracted, gamma contracted inner index * gamma output outer contracted := by
    simp_rw [hmetricDerivative]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hcross : (∑ output, ∑ contracted, gamma output inner index *
        (q point output contracted * gamma contracted outer test)) =
        ∑ row, ∑ column, gamma row inner index * gamma column outer test * q point row column := by
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro column _
      ring
    rw [hcross, add_sub_cancel_right]
    calc
      _ = ∑ output, q point output test * ∑ contracted,
          gamma contracted inner index * gamma output outer contracted := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro output _
        apply Finset.sum_congr rfl
        intro contracted _
        ring
      _ = _ := by simp only [Finset.mul_sum]
  have hfirstQ := hquadratic first second
  have hsecondQ := hquadratic second first
  have hcurvature : (∑ output, q point output test *
      coordinateRiemannComponent q point output first second index) =
      (∑ output, partialDerivative first (fun other => coordinateChristoffel q other output second index) point *
        q point output test) -
      (∑ output, partialDerivative second (fun other => coordinateChristoffel q other output first index) point *
        q point output test) +
      (∑ output, q point output test * ∑ contracted, gamma contracted second index * gamma output first contracted) -
      (∑ output, q point output test * ∑ contracted, gamma contracted first index * gamma output second contracted) := by
    calc
      _ = ∑ output, (
          partialDerivative first (fun other => coordinateChristoffel q other output second index) point *
              q point output test -
            partialDerivative second (fun other => coordinateChristoffel q other output first index) point *
              q point output test +
            (q point output test * ∑ contracted, gamma contracted second index * gamma output first contracted) -
            (q point output test * ∑ contracted, gamma contracted first index * gamma output second contracted)) := by
        apply Finset.sum_congr rfl
        intro output _
        simp only [coordinateRiemannComponent, Finset.sum_sub_distrib, gamma]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hleibnizFirst := hleibniz first second
  have hleibnizSecond := hleibniz second first
  rw [hfirstDerivative] at hleibnizFirst
  rw [hsecondDerivative] at hleibnizSecond
  change _ = _ + liftedPair base point (derivative second index point) (derivative first test point)
    at hleibnizFirst
  change _ = _ + liftedPair base point (derivative first index point) (derivative second test point)
    at hleibnizSecond
  rw [hfirstCross] at hleibnizFirst
  rw [hsecondCross] at hleibnizSecond
  simp only [Finset.sum_add_distrib] at hleibnizFirst hleibnizSecond
  change (∑ output, q point output test * coordinateRiemannComponent q point output first second index) = _
  rw [hcurvature]
  rw [pairLeft_apply] at hcommutator
  dsimp only [gamma,q] at hfirstQ hsecondQ ⊢
  linarith only [hleibnizFirst, hleibnizSecond, hcommutator, hfirstQ, hsecondQ]

end

end JSPPenrose.WarpedGraph
