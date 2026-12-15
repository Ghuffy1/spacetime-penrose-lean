module

public import JSPPenrose.WeakReflectionParity
public import JSPPenrose.LocalReflectedWeakSolution

/-!
An even weak solution for a reflected principal matrix has an even scalar
source. This is a consequence of the actual weak equation. It allows a
new tangentially differentiated equation to re-enter the same one-sided
regularity argument without prescribing the parity of its constructed
L2 forcing field.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

private theorem reflectedMatrix_reflection_of_ne
    (normal : SpatialIndex) (matrix : TensorField) (point : SpatialPoint)
    (hpoint : point normal ≠ 0) (row column : SpatialIndex) :
    reflectedMatrix normal matrix (reflection normal point) row column =
      reflectionSign normal row * reflectionSign normal column *
        reflectedMatrix normal matrix point row column := by
  let sign := reflectionSign normal row * reflectionSign normal column
  have hsquare : sign * sign = 1 := by
    dsimp only [sign]
    calc
      (reflectionSign normal row * reflectionSign normal column) *
          (reflectionSign normal row * reflectionSign normal column) =
        (reflectionSign normal row * reflectionSign normal row) *
          (reflectionSign normal column * reflectionSign normal column) := by ring
      _ = 1 := by rw [reflectionSign_mul_self, reflectionSign_mul_self, one_mul]
  change signedExtension normal sign (fun other => matrix other row column)
      (reflection normal point) =
    sign * signedExtension normal sign (fun other => matrix other row column) point
  rcases lt_or_gt_of_ne hpoint with hnegative | hpositive
  · have hreflected : 0 ≤ reflection normal point normal := by
      rw [reflection_apply_normal]
      exact (neg_pos.mpr hnegative).le
    rw [signedExtension_of_nonneg normal sign _ hreflected,
      signedExtension_of_neg normal sign _ hnegative, ← mul_assoc, hsquare, one_mul]
  · rw [signedExtension_reflection normal sign _ hpositive,
      signedExtension_of_nonneg normal sign _ hpositive.le]

private theorem reflection_preserves_ball
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ) :
    MeasurePreserving (reflection normal) (volume.restrict (ball base radius))
      (volume.restrict (ball base radius)) := by
  have hpreimage : reflection normal ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center normal base hbase]
  have h := (reflection normal).measurePreserving.restrict_preimage
    (s := ball base radius) isOpen_ball.measurableSet
  rwa [hpreimage] at h

/-- The local principal identity has the reflection symmetry almost everywhere,
including when its chosen global extension has different values outside the ball. -/
theorem reflected_principal_parity_on_ball
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (matrix : TensorField) (operator : FullEllipticOp 3)
    (hprincipal : ∀ point ∈ ball base radius,
      operator.a point = reflectedMatrix normal matrix point) :
    ∀ row column, (fun point => operator.a (reflection normal point) row column)
      =ᵐ[volume.restrict (ball base radius)]
        fun point => reflectionSign normal row * reflectionSign normal column *
          operator.a point row column := by
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  intro row column
  filter_upwards [ae_restrict_of_ae hnonzero,
    ae_restrict_mem isOpen_ball.measurableSet] with point hnonzeroPoint hpoint
  have hreflected : reflection normal point ∈ ball base radius := by
    simpa only [mem_ball, reflection_dist_center normal base hbase] using hpoint
  rw [hprincipal point hpoint, hprincipal (reflection normal point) hreflected]
  exact reflectedMatrix_reflection_of_ne normal matrix point hnonzeroPoint row column

/-- Source parity follows by reflecting each compact test function in the weak
PDE, then using uniqueness of locally integrable distributions. -/
theorem source_even_of_reflected_localWeakSol
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (matrix : TensorField) (operator : FullEllipticOp 3)
    (hprincipal : ∀ point ∈ ball base radius,
      operator.a point = reflectedMatrix normal matrix point)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (function source : L2D (ball base radius))
    (gradient : SpatialIndex → L2D (ball base radius))
    (hweak : HasWeakGradOn (ball base radius) function (fun index => gradient index))
    (heven : (fun point => function (reflection normal point))
      =ᵐ[volume.restrict (ball base radius)] function)
    (hsolution : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      source function (fun index => gradient index)) :
    (fun point => source (reflection normal point))
      =ᵐ[volume.restrict (ball base radius)] source := by
  let region := ball base radius
  have hmeasure := reflection_preserves_ball normal base hbase radius
  have hsourceMem : MemLp (fun point => source (reflection normal point)) 2
      (volume.restrict region) :=
    (Lp.memLp source).comp_measurePreserving hmeasure
  have hmatrix := reflected_principal_parity_on_ball normal base hbase radius matrix
    operator hprincipal
  have hgradientParity := weak_gradient_parity_of_even_value normal base hbase radius
    function (fun index => gradient index) (Lp.memLp function)
    (fun index => Lp.memLp (gradient index)) hweak heven
  have htestIdentity (test : SpatialPoint → ℝ)
      (htest : ContDiff ℝ (⊤ : ℕ∞) test) (hsupport : HasCompactSupport test)
      (hsubset : tsupport test ⊆ region) :
      (∫ point in region, source (reflection normal point) * test point) =
        ∫ point in region, source point * test point := by
    let reflectedTest : SpatialPoint → ℝ := fun point => test (reflection normal point)
    have hreflectedTest : IsTest region reflectedTest :=
      isTest_reflected normal (fun point hpoint => by
        simpa only [region, mem_ball, reflection_dist_center normal base hbase] using hpoint)
        ⟨htest, hsupport, hsubset⟩
    have hprincipalIntegral (row column : SpatialIndex) :
        (∫ point in region, operator.a point row column * gradient row point *
          partialD column reflectedTest point) =
        ∫ point in region, operator.a point row column * gradient row point *
          partialD column test point := by
      calc
        _ = ∫ point in region, operator.a (reflection normal point) row column *
            gradient row (reflection normal point) *
              partialD column reflectedTest (reflection normal point) :=
          (hmeasure.integral_comp (reflection normal).toHomeomorph.measurableEmbedding
            (fun point => operator.a point row column * gradient row point *
              partialD column reflectedTest point)).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hmatrix row column, hgradientParity row] with point hmatrixPoint hgradientPoint
          have htestDerivative : partialD column reflectedTest (reflection normal point) =
              reflectionSign normal column * partialD column test point := by
            change partialDerivative column (fun other => test (reflection normal other))
              (reflection normal point) = _
            rw [partialDerivative_comp_reflection (htest.differentiable (by simp)),
              reflection_involutive]
            rfl
          rw [hmatrixPoint, htestDerivative]
          calc
            (reflectionSign normal row * reflectionSign normal column * operator.a point row column) *
                gradient row (reflection normal point) *
                  (reflectionSign normal column * partialD column test point) =
              operator.a point row column *
                (reflectionSign normal row * gradient row (reflection normal point)) *
                  partialD column test point *
                    (reflectionSign normal column * reflectionSign normal column) := by ring
            _ = operator.a point row column * gradient row point * partialD column test point := by
              rw [reflectionSign_mul_self, mul_one, ← hgradientPoint]
    have hsourceIntegral : (∫ point in region, source point * reflectedTest point) =
        ∫ point in region, source (reflection normal point) * test point := by
      calc
        _ = ∫ point in region, source (reflection normal point) *
            reflectedTest (reflection normal point) :=
          (hmeasure.integral_comp (reflection normal).toHomeomorph.measurableEmbedding
            (fun point => source point * reflectedTest point)).symm
        _ = _ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun point => by
            simp only [reflectedTest, reflection_involutive]
    have horiginal := hsolution test htest hsupport hsubset
    have hreflected := hsolution reflectedTest hreflectedTest.1 hreflectedTest.2.1 hreflectedTest.2.2
    simp only [htransport, hzeroth, zero_mul, integral_zero, Finset.sum_const_zero,
      add_zero] at horiginal hreflected
    have hsum : (∑ row, ∑ column, ∫ point in region,
        operator.a point row column * gradient row point * partialD column reflectedTest point) =
      ∑ row, ∑ column, ∫ point in region,
        operator.a point row column * gradient row point * partialD column test point :=
      Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun column _ => hprincipalIntegral row column
    exact hsourceIntegral.symm.trans (hreflected.symm.trans (hsum.trans horiginal))
  apply EllipticPdes.ae_eq_of_forall_integral_smul_eq (Ω := ⟨region, isOpen_ball⟩)
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      (hsourceMem.locallyIntegrable (by norm_num)))
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp source).locallyIntegrable (by norm_num)))
  intro test htest hsupport hsubset
  have hglobal (value : SpatialPoint → ℝ) :
      (∫ point, test point • value point) = ∫ point in region, value point * test point := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := region) (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset h)), zero_smul])]
    exact integral_congr_ae (Eventually.of_forall fun point => by simp only [smul_eq_mul]; ring)
  rw [hglobal, hglobal]
  exact htestIdentity test htest hsupport hsubset

/-- Natural entry point for a full-ball H1 weak solution. -/
theorem source_even_of_reflected_isLocalWeakSolution
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (matrix : TensorField) (operator : FullEllipticOp 3)
    (hprincipal : ∀ point ∈ ball base radius,
      operator.a point = reflectedMatrix normal matrix point)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (solution : H1amb (ball base radius)) (source : L2D (ball base radius))
    (hsolution : IsLocalWeakSolution operator (ball base radius) solution source)
    (heven : (fun point => solution 0 (reflection normal point))
      =ᵐ[volume.restrict (ball base radius)] solution 0) :
    (fun point => source (reflection normal point))
      =ᵐ[volume.restrict (ball base radius)] source := by
  have hlocal : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      source (solution 0) (fun index => solution index.succ) :=
    (isLocalWeakSolution_iff_localWeakSol operator hsolution.1
      (u := (solution 0 : SpatialPoint → ℝ)) (f := (source : SpatialPoint → ℝ))
      (G := fun index => (solution index.succ : SpatialPoint → ℝ))
      EventuallyEq.rfl (fun _ => EventuallyEq.rfl) EventuallyEq.rfl).mp hsolution
  exact source_even_of_reflected_localWeakSol normal base hbase radius matrix operator hprincipal
    htransport hzeroth (solution 0) source (fun index => solution index.succ)
    (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hsolution.1) heven hlocal

end JSPPenrose.NeumannReflection
