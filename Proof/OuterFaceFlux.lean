module
public import JSPPenrose.FaceCenteredOddFlux
public import JSPPenrose.EvenSourceMorrey
public import PrivateJoin.OddProductC2
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Odd reflection of the weak flux from the positive patch, without any bound on the normal flux at the face. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.OuterFace
open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity NeumannReflection
open ManifoldMixedGraph.ArtificialDirichlet

def conjugateCoefficient (normal : SpatialIndex) (coefficient : SpatialPoint →L[ℝ] SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (coefficient.comp (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugateCoefficient_apply (normal : SpatialIndex)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint) :
    conjugateCoefficient normal coefficient vector =
      reflection normal (coefficient (reflection normal vector)) := rfl

theorem conjugateCoefficient_coercive (normal : SpatialIndex)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (ellipticity : ℝ)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient vector) vector)
    (vector : SpatialPoint) :
    ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (conjugateCoefficient normal coefficient vector) vector := by
  have hinner : inner ℝ (conjugateCoefficient normal coefficient vector) vector =
      inner ℝ (coefficient (reflection normal vector)) (reflection normal vector) := by
    calc
      _ = inner ℝ (reflection normal (coefficient (reflection normal vector)))
          (reflection normal (reflection normal vector)) := by
        rw [conjugateCoefficient_apply, reflection_involutive]
      _ = _ := (reflection normal).inner_map_map _ _
  rw [hinner]
  simpa only [(reflection normal).norm_map] using hcoercive (reflection normal vector)

def reflectedCoefficient (normal : SpatialIndex)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (point : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  if 0 ≤ point normal then coefficient point
  else conjugateCoefficient normal (coefficient (reflection normal point))

def oddVector (normal : SpatialIndex) (vector : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    SpatialPoint :=
  if 0 ≤ point normal then vector point else -(reflection normal (vector (reflection normal point)))

theorem oddVector_apply (normal : SpatialIndex) (vector : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) (index : SpatialIndex) :
    oddVector normal vector point index = signedExtension normal (-reflectionSign normal index)
      (fun other => vector other index) point := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [oddVector, ite_eq_left hpoint, signedExtension_of_nonneg normal _ _ hpoint]
  · simp only [oddVector, ite_eq_right hpoint, signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint),
      PiLp.neg_apply, reflection_apply, neg_mul]


theorem conjugateCoefficient_continuous (normal : SpatialIndex) :
    Continuous (conjugateCoefficient normal) := by
  exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

theorem reflectedCoefficient_measurable
    (normal : SpatialIndex) (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : Measurable coefficient) :
    Measurable (reflectedCoefficient normal coefficient) := by
  apply Measurable.ite
    (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
    hcoefficient
  exact (conjugateCoefficient_continuous normal).measurable.comp
    (hcoefficient.comp (reflection normal).continuous.measurable)

theorem oddVector_measurable (normal : SpatialIndex) (field : SpatialPoint → SpatialPoint)
    (hfield : Measurable field) : Measurable (oddVector normal field) := by
  apply Measurable.ite
    (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
    hfield
  exact ((reflection normal).continuous.measurable.comp
    (hfield.comp (reflection normal).continuous.measurable)).neg

theorem oddVector_linear_flux
    (normal : SpatialIndex) (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (derivative drift : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    oddVector normal (fun other => coefficient other (derivative other) + drift other) point =
      reflectedCoefficient normal coefficient point (oddVector normal derivative point) +
        oddVector normal drift point := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [oddVector, reflectedCoefficient, ite_eq_left hpoint]
  · simp only [oddVector, reflectedCoefficient, ite_eq_right hpoint, conjugateCoefficient_apply,
      map_neg, reflection_involutive, map_add, neg_add_rev]
    abel

theorem oddVector_eq_signed_components
    (normal : SpatialIndex) (field : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    oddVector normal field point = WithLp.toLp 2 (fun row =>
      signedExtension normal (-reflectionSign normal row) (fun other => field other row) point) := by
  ext row
  exact oddVector_apply normal field point row


theorem ae_reflected_half_ball
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (property : SpatialPoint → Prop)
    (hproperty : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal), property point) :
    ∀ᵐ point ∂volume.restrict (ball base radius),
      if 0 ≤ point normal then property point else property (reflection normal point) := by
  have hglobal := (ae_restrict_iff'
    (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))).mp hproperty
  have hreflected := (reflection normal).measurePreserving.quasiMeasurePreserving.ae hglobal
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [ae_restrict_of_ae hglobal, ae_restrict_of_ae hreflected,
    ae_restrict_of_ae hnonzero, ae_restrict_mem isOpen_ball.measurableSet]
    with point hpoint hreflect hnonzero hball
  by_cases hupper : 0 ≤ point normal
  · rw [ite_eq_left hupper]
    exact hpoint ⟨hball, lt_of_le_of_ne hupper (Ne.symm hnonzero)⟩
  · rw [ite_eq_right hupper]
    apply hreflect
    refine ⟨?_, ?_⟩
    · simpa only [mem_ball, reflection_dist_center normal base hbase] using hball
    · change 0 < (reflection normal point) normal
      rw [reflection_apply_normal]
      exact neg_pos.mpr (lt_of_not_ge hupper)


theorem odd_vector_weak_equation_of_local_L2_tests
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (flux : SpatialIndex → L2D (ball base radius ∩ upperHalfSpace normal))
    (source : L2D (ball base radius ∩ upperHalfSpace normal))
    (hlocal : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball base radius ∩ upperHalfSpace normal) test →
        (∑ column, ∫ point in ball base radius ∩ upperHalfSpace normal,
          flux column point * partialD column test point) =
          ∫ point in ball base radius ∩ upperHalfSpace normal, source point * test point) :
    let hupper : MeasurableSet (ball base radius ∩ upperHalfSpace normal) := (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))
    ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
      (∫ point in ball base radius,
        inner ℝ
          (WithLp.toLp 2 (fun row : SpatialIndex =>
            signedExtension normal (-reflectionSign normal row)
              (extendL2 hupper (flux row)) point))
          (gradient test point)) =
        ∫ point in ball base radius,
          signedExtension normal (-1) (extendL2 hupper source) point * test point := by
  dsimp only
  have hupper : MeasurableSet (ball base radius ∩ upperHalfSpace normal) := measurableSet_ball.inter (measurableSet_upperHalfSpace normal)
  intro test htest
  have h := odd_flux_identity_of_local_L2_tests_at_face_center normal base hbase radius
    flux source hlocal test htest
  have hterm (row : SpatialIndex) : IntegrableOn (fun point =>
      signedExtension normal (-reflectionSign normal row)
        (extendL2 hupper (flux row)) point * partialD row test point)
      (ball base radius) volume :=
    (memLp_signedExtension_on_ball normal _ radius base hbase
      ((Lp.memLp (extendL2 hupper (flux row))).mono_measure Measure.restrict_le_self)).integrable_mul
        (htest.memLp_partialD row)
  have hleft : (∑ row, ∫ point,
      signedExtension normal (-reflectionSign normal row)
        (extendL2 hupper (flux row)) point * partialD row test point) =
      ∫ point in ball base radius,
        inner ℝ
          (WithLp.toLp 2 (fun row : SpatialIndex =>
            signedExtension normal (-reflectionSign normal row)
              (extendL2 hupper (flux row)) point))
          (gradient test point) := by
    calc
      _ = ∑ row, ∫ point in ball base radius,
          signedExtension normal (-reflectionSign normal row)
            (extendL2 hupper (flux row)) point * partialD row test point := by
        apply Finset.sum_congr rfl
        intro row _
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hp
        have hzero : partialD row test point = 0 := by
          simp only [partialD, fderiv_of_notMem_tsupport ℝ
            (fun hm => hp (htest.tsupport_subset hm)), ContinuousLinearMap.zero_apply]
        rw [hzero, mul_zero]
      _ = ∫ point in ball base radius, ∑ row,
          signedExtension normal (-reflectionSign normal row)
            (extendL2 hupper (flux row)) point * partialD row test point :=
        (integral_finsetSum _ (fun row _ => hterm row)).symm
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by
          simp only [PiLp.inner_apply, PiLp.toLp_apply, Real.inner_apply, gradient_coordinate_apply,
            partialD, partialDerivative, spatialDirection]
  have hright : (∫ point,
      signedExtension normal (-1) (extendL2 hupper source) point * test point) =
      ∫ point in ball base radius,
        signedExtension normal (-1) (extendL2 hupper source) point * test point := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro point hp
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hp (htest.tsupport_subset hm)), mul_zero]
  exact hleft.symm.trans (h.trans hright)


/-- A Lebesgue class on the strict half-ball can be evaluated after reflection on the whole ball. The reflecting plane is a null set. -/
theorem signed_extension_local_congr (normal : SpatialIndex) (r sign : ℝ)
    {f g : SpatialPoint → ℝ}
    (h : f =ᵐ[volume.restrict (ball 0 r ∩ upperHalfSpace normal)] g) :
    signedExtension normal sign f =ᵐ[volume.restrict (ball 0 r)] signedExtension normal sign g := by
  have ht := ae_reflected_half_ball normal 0 (by simp) r _ h
  filter_upwards [ht] with x hx
  by_cases hp : 0≤x normal
  · simpa only [ite_eq_left hp, signedExtension_of_nonneg normal sign _ hp] using hx
  · simp only [ite_eq_right hp] at hx
    simp only [signedExtension_of_neg normal sign _ (lt_of_not_ge hp), hx]

theorem odd_weak_flux_from_upper_tests (r : ℝ)
    (F : SpatialPoint → SpatialPoint) (S : SpatialPoint → ℝ)
    (hF : MemLp F 2 (volume.restrict (ball 0 r ∩ upperHalfSpace 0)))
    (hS : MemLp S 2 (volume.restrict (ball 0 r ∩ upperHalfSpace 0)))
    (hlocal : ∀ t : SpatialPoint → ℝ, IsTestFn (ball 0 r ∩ upperHalfSpace 0) t →
      (∫ x in ball 0 r ∩ upperHalfSpace 0, inner ℝ (F x) (gradient t x)) =
      ∫ x in ball 0 r ∩ upperHalfSpace 0, S x*t x) :
    ∀ t : SpatialPoint → ℝ, IsTestFn (ball 0 r) t →
      (∫ x in ball 0 r, inner ℝ (oddVector 0 F x) (gradient t x)) =
      ∫ x in ball 0 r, signedExtension 0 (-1) S x*t x := by
  let O := ball (0:SpatialPoint) r ∩ upperHalfSpace 0
  have hO : MeasurableSet O := measurableSet_ball.inter (measurableSet_upperHalfSpace 0)
  let J := fun i : SpatialIndex => (hF.eval_piLp i).toLp (fun y => F y i)
  let T := hS.toLp S
  have hJ (i : SpatialIndex) : (J i : SpatialPoint → ℝ) =ᵐ[volume.restrict O] fun y => F y i :=
    (hF.eval_piLp i).coeFn_toLp
  have hT : (T : SpatialPoint → ℝ) =ᵐ[volume.restrict O] S := hS.coeFn_toLp
  have tests (t : SpatialPoint → ℝ) (ht : IsTestFn O t) :
      (∑ i, ∫ x in O, J i x*partialD i t x) = ∫ x in O, T x*t x := by
    have hterm (i : SpatialIndex) : IntegrableOn (fun x => J i x*partialD i t x) O volume := (Lp.memLp (J i)).integrable_mul (ht.memLp_partialD i)
    rw [← integral_finsetSum _ (fun i _ => hterm i)]
    calc
      _ = ∫ x in O, inner ℝ (F x) (gradient t x) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hJ] with x hx
        simp only [hx, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
          partialD, partialDerivative, spatialDirection, mul_comm]
      _ = _ := hlocal t ht
      _ = _ := integral_congr_ae (hT.mono fun x hx => congrArg (fun v : ℝ => v*t x) hx.symm)
  have extend {g : SpatialPoint → ℝ} (P : L2D O)
      (hp : (P : SpatialPoint → ℝ) =ᵐ[volume.restrict O] g) :
      (extendL2 hO P : SpatialPoint → ℝ) =ᵐ[volume.restrict O] g := by
    filter_upwards [ae_restrict_of_ae (coeFn_extendL2 hO P), hp, ae_restrict_mem hO] with x hx hg hm
    exact hx.trans ((indicator_of_mem hm _).trans hg)
  have j (i : SpatialIndex) := signed_extension_local_congr 0 r (-reflectionSign 0 i) (extend (J i) (hJ i))
  have s := signed_extension_local_congr 0 r (-1) (extend T hT)
  intro t ht
  have key := odd_vector_weak_equation_of_local_L2_tests 0 (0:SpatialPoint) (by simp) r J T tests t ht
  calc
    _ = ∫ x in ball 0 r, inner ℝ (WithLp.toLp 2 (fun i : SpatialIndex =>
      signedExtension 0 (-reflectionSign 0 i) (extendL2 hO (J i)) x)) (gradient t x) := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr j] with x hx
      congr 1
      ext i
      exact (oddVector_apply 0 F x i).trans (hx i).symm
    _ = _ := key
    _ = _ := integral_congr_ae (s.mono fun x hx => congrArg (fun v : ℝ => v*t x) hx)

end JSPPenrose.OuterFace
#print axioms JSPPenrose.OuterFace.odd_weak_flux_from_upper_tests

