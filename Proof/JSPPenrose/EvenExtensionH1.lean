module

public import JSPPenrose.ReflectedScalarWeakSolution
public import JSPPenrose.ScalarSourceL2Bound

/-!
Reflection preserves the local H1 class of a scalar that is C1 on a
closed upper half-ball. The scalar is extended evenly. The normal
derivative is extended oddly and the tangential derivatives evenly.
Each squared L2 norm on the full ball is twice its upper-half-ball
value. No boundary value or normal derivative condition is required.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {dimension : ℕ}

theorem integral_signedExtension_sq_on_ball (normal : Fin dimension) (sign radius : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : MemLp function 2
      (volume.restrict (Metric.ball base radius ∩ upperHalfSpace normal))) :
    (∫ point in Metric.ball base radius, (signedExtension normal sign function point) ^ 2) =
      (1 + sign ^ 2) *
        (∫ point in Metric.ball base radius ∩ upperHalfSpace normal, function point ^ 2) := by
  let region := Metric.ball base radius
  let upper := region ∩ upperHalfSpace normal
  let lower := region ∩ lowerHalfSpace normal
  have hupper : MeasurableSet upper :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hlower : MeasurableSet lower :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_lowerHalfSpace normal)
  have hdisjoint : Disjoint upper lower := by
    apply Set.disjoint_left.mpr
    intro point hpoint hother
    exact Set.disjoint_left.mp (disjoint_halfSpaces normal) hpoint.2 hother.2
  have hsplit : region =ᵐ[volume] upper ∪ lower := by
    have h := ae_eq_set_inter (EventuallyEqSet.rfl : region =ᵐ[volume] region)
      (univ_ae_eq_union normal)
    simpa only [Set.inter_univ, Set.inter_union_distrib_left, upper, lower] using h
  have hfull : MemLp (signedExtension normal sign function) 2 (volume.restrict region) :=
    memLp_signedExtension_on_ball normal sign radius base hbase hfunction
  have hfullSquare := hfull.integrable_sq
  have hreflection : MeasurePreserving (reflection normal)
      (volume.restrict lower) (volume.restrict upper) := by
    have hpreimage : reflection normal ⁻¹' upper = lower := by
      ext point
      simp only [upper, lower, region, Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball,
        reflection_dist_center normal base hbase, upperHalfSpace, lowerHalfSpace,
        Set.mem_ofPred_eq, reflection_apply_normal, neg_pos]
    simpa only [hpreimage] using
      (reflection normal).measurePreserving.restrict_preimage_emb
        (reflection normal).toHomeomorph.measurableEmbedding upper
  have hreflectedIntegral :
      (∫ point in lower, function (reflection normal point) ^ 2) =
        ∫ point in upper, function point ^ 2 :=
    hreflection.integral_comp (reflection normal).toHomeomorph.measurableEmbedding
      (fun point => function point ^ 2)
  have hupperIntegral :
      (∫ point in upper, (signedExtension normal sign function point) ^ 2) =
        ∫ point in upper, function point ^ 2 := by
    apply setIntegral_congr_fun hupper
    intro point hpoint
    change signedExtension normal sign function point ^ 2 = function point ^ 2
    rw [signedExtension_of_nonneg normal sign function hpoint.2.le]
  have hlowerIntegral :
      (∫ point in lower, (signedExtension normal sign function point) ^ 2) =
        sign ^ 2 * (∫ point in upper, function point ^ 2) := by
    calc
      _ = ∫ point in lower, sign ^ 2 * function (reflection normal point) ^ 2 := by
        apply setIntegral_congr_fun hlower
        intro point hpoint
        change signedExtension normal sign function point ^ 2 =
          sign ^ 2 * function (reflection normal point) ^ 2
        rw [signedExtension_of_neg normal sign function hpoint.2, mul_pow]
      _ = sign ^ 2 * (∫ point in lower, function (reflection normal point) ^ 2) :=
        integral_const_mul _ _
      _ = _ := by rw [hreflectedIntegral]
  calc
    _ = ∫ point in upper ∪ lower, (signedExtension normal sign function point) ^ 2 :=
      setIntegral_congr_set hsplit
    _ = (∫ point in upper, (signedExtension normal sign function point) ^ 2) +
        ∫ point in lower, (signedExtension normal sign function point) ^ 2 :=
      setIntegral_union hdisjoint hlower
        (IntegrableOn.mono_set hfullSquare (show upper ⊆ region from Set.inter_subset_left))
        (IntegrableOn.mono_set hfullSquare (show lower ⊆ region from Set.inter_subset_left))
    _ = (1 + sign ^ 2) * (∫ point in upper, function point ^ 2) := by
      rw [hupperIntegral, hlowerIntegral]
      ring

theorem memLp_signedExtension_norm_sq_on_ball (normal : Fin dimension) (sign radius : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : MemLp function 2
      (volume.restrict (Metric.ball base radius ∩ upperHalfSpace normal))) :
    ∃ hextension : MemLp (signedExtension normal sign function) 2
        (volume.restrict (Metric.ball base radius)),
      ‖hextension.toLp (signedExtension normal sign function)‖ ^ 2 =
        (1 + sign ^ 2) * ‖hfunction.toLp function‖ ^ 2 := by
  refine ⟨memLp_signedExtension_on_ball normal sign radius base hbase hfunction, ?_⟩
  rw [lp_norm_sq_eq_integral_sq, lp_norm_sq_eq_integral_sq]
  exact integral_signedExtension_sq_on_ball normal sign radius base hbase hfunction

theorem memLp_signedExtension_norm_sq_on_ball_of_abs_eq_one
    (normal : Fin dimension) (sign radius : ℝ) (hsign : |sign| = 1)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : MemLp function 2
      (volume.restrict (Metric.ball base radius ∩ upperHalfSpace normal))) :
    ∃ hextension : MemLp (signedExtension normal sign function) 2
        (volume.restrict (Metric.ball base radius)),
      ‖hextension.toLp (signedExtension normal sign function)‖ ^ 2 =
        2 * ‖hfunction.toLp function‖ ^ 2 := by
  obtain ⟨hextension, hnorm⟩ :=
    memLp_signedExtension_norm_sq_on_ball normal sign radius base hbase hfunction
  have hsquare : sign ^ 2 = 1 := by
    have h := congrArg (fun value : ℝ => value ^ 2) hsign
    simpa only [sq_abs, one_pow] using h
  exact ⟨hextension, by simpa only [hsquare, one_add_one_eq_two] using hnorm⟩

theorem memLp_evenExtension_norm_sq_on_ball (normal : Fin dimension) (radius : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : MemLp function 2
      (volume.restrict (Metric.ball base radius ∩ upperHalfSpace normal))) :
    ∃ hextension : MemLp (evenExtension normal function) 2
        (volume.restrict (Metric.ball base radius)),
      ‖hextension.toLp (evenExtension normal function)‖ ^ 2 =
        2 * ‖hfunction.toLp function‖ ^ 2 := by
  exact memLp_signedExtension_norm_sq_on_ball_of_abs_eq_one normal 1 radius (by norm_num)
    base hbase hfunction

theorem memLp_gradientExtension_norm_sq_on_ball (normal index : Fin dimension) (radius : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (gradient : Fin dimension → CoordinateSpace dimension → ℝ)
    (hgradient : MemLp (gradient index) 2
      (volume.restrict (Metric.ball base radius ∩ upperHalfSpace normal))) :
    ∃ hextension : MemLp (gradientExtension normal gradient index) 2
        (volume.restrict (Metric.ball base radius)),
      ‖hextension.toLp (gradientExtension normal gradient index)‖ ^ 2 =
        2 * ‖hgradient.toLp (gradient index)‖ ^ 2 := by
  exact memLp_signedExtension_norm_sq_on_ball_of_abs_eq_one normal
    (reflectionSign normal index) radius (abs_reflectionSign normal index) base hbase hgradient

theorem evenExtension_H1_on_ball (normal : Fin dimension) (radius : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    {function : CoordinateSpace dimension → ℝ}
    (hregularity : ContDiffOn ℝ 1 function
      (Metric.closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hfunction : MemLp function 2
      (volume.restrict (Metric.ball base radius ∩ upperHalfSpace normal)))
    (hgradient : ∀ index, MemLp (partialD index function) 2
      (volume.restrict (Metric.ball base radius ∩ upperHalfSpace normal))) :
    HasWeakGradOn (Metric.ball base radius) (evenExtension normal function)
      (gradientExtension normal (fun index => partialD index function)) ∧
    ∃ hextension : MemLp (evenExtension normal function) 2
        (volume.restrict (Metric.ball base radius)),
      ‖hextension.toLp (evenExtension normal function)‖ ^ 2 =
        2 * ‖hfunction.toLp function‖ ^ 2 ∧
      ∀ index, ∃ hderivative : MemLp
          (gradientExtension normal (fun coordinate => partialD coordinate function) index) 2
          (volume.restrict (Metric.ball base radius)),
        ‖hderivative.toLp
          (gradientExtension normal (fun coordinate => partialD coordinate function) index)‖ ^ 2 =
          2 * ‖(hgradient index).toLp (partialD index function)‖ ^ 2 := by
  refine ⟨hasWeakGradOn_evenExtension_halfBall normal radius base hbase hregularity, ?_⟩
  obtain ⟨hextension, hnorm⟩ :=
    memLp_evenExtension_norm_sq_on_ball normal radius base hbase hfunction
  refine ⟨hextension, hnorm, ?_⟩
  intro index
  exact memLp_gradientExtension_norm_sq_on_ball normal index radius base hbase
    (fun coordinate => partialD coordinate function) (hgradient index)

end JSPPenrose.NeumannReflection
