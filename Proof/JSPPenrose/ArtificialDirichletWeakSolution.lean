module

public import JSPPenrose.ArtificialDirichletWeakReflection
public import EllipticPdes.Regularity.Local.WeakSolution

/-!
The odd reflection of an actual upper H01 graph solves the reflected
matrix equation. The local source is an arbitrary L2 class. Its odd
extension may have a jump at the flat face.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

theorem signedExtension_congr_ae
    (normal : SpatialIndex) (sign : ℝ) {first second : SpatialPoint → ℝ}
    (hequal : first =ᵐ[volume] second) :
    signedExtension normal sign first =ᵐ[volume] signedExtension normal sign second := by
  have hreflection : QuasiMeasurePreserving (reflection normal) volume volume :=
    (reflection normal).measurePreserving.quasiMeasurePreserving
  filter_upwards [hequal, hreflection.ae_eq_comp hequal] with point hpoint hreflected
  by_cases hnormal : 0 ≤ point normal
  · simpa only [signedExtension_of_nonneg normal sign _ hnormal] using hpoint
  · simp only [signedExtension_of_neg normal sign _ (lt_of_not_ge hnormal)]
    exact congrArg (fun value : ℝ => sign * value) hreflected

theorem zeroExtended_difference_reflection_ae
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    (normal : SpatialIndex) (sign : ℝ)
    (hpositive : ∀ point ∈ region, 0 < point normal) (value : L2D region) :
    (fun point => extendL2 hregion value point -
      sign * extendL2 hregion value (reflection normal point)) =ᵐ[volume]
        signedExtension normal (-sign) (extendL2 hregion value) := by
  classical
  have hreflection : QuasiMeasurePreserving (reflection normal) volume volume :=
    (reflection normal).measurePreserving.quasiMeasurePreserving
  filter_upwards [coeFn_extendL2 hregion value,
    hreflection.ae_eq_comp (coeFn_extendL2 hregion value)] with point hpoint hreflected
  change extendL2 hregion value (reflection normal point) =
    region.indicator (value : SpatialPoint → ℝ) (reflection normal point) at hreflected
  by_cases hnormal : 0 ≤ point normal
  · have hnot : reflection normal point ∉ region := by
      intro hmember
      have hstrict := hpositive _ hmember
      rw [reflection_apply_normal] at hstrict
      linarith
    rw [signedExtension_of_nonneg normal (-sign) _ hnormal,
      hreflected, indicator_of_notMem hnot, mul_zero, sub_zero]
  · have hnot : point ∉ region := fun hmember =>
      (lt_of_not_ge hnormal).not_ge (hpositive point hmember).le
    rw [signedExtension_of_neg normal (-sign) _ (lt_of_not_ge hnormal),
      hpoint, indicator_of_notMem hnot]
    ring

theorem oddScalar_zeroExtension_signed_ae
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    (normal : SpatialIndex) (hpositive : ∀ point ∈ region, 0 < point normal)
    (value : L2D region) :
    oddScalar normal (extendL2 hregion value) =ᵐ[volume]
      signedExtension normal (-1) (extendL2 hregion value) := by
  change (fun point : SpatialPoint => extendL2 hregion value point -
    extendL2 hregion value (reflection normal point)) =ᵐ[volume]
      signedExtension normal (-1) (extendL2 hregion value)
  simpa only [one_mul] using
    zeroExtended_difference_reflection_ae hregion normal 1 hpositive value

theorem oddGradient_zeroExtension_signed_ae
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    (normal : SpatialIndex) (hpositive : ∀ point ∈ region, 0 < point normal)
    (graph : H1amb region) (direction : SpatialIndex) :
    oddGradient normal (fun index => extendL2 hregion (graph index.succ)) direction =ᵐ[volume]
      signedExtension normal (-reflectionSign normal direction)
        (extendL2 hregion (graph direction.succ)) := by
  exact zeroExtended_difference_reflection_ae hregion normal
    (reflectionSign normal direction) hpositive (graph direction.succ)

theorem zeroExtended_matrix_flux_ae
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (graph : H1amb region) (flux : SpatialIndex → L2D region)
    (hflux : ∀ column, (flux column : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      fun point => ∑ row, matrix point row column * graph row.succ point)
    (column : SpatialIndex) :
    (extendL2 hregion (flux column) : SpatialPoint → ℝ) =ᵐ[volume]
      fun point => ∑ row, matrix point row column * extendL2 hregion (graph row.succ) point := by
  classical
  have hlocal := (ae_restrict_iff' hregion).mp (hflux column)
  filter_upwards [coeFn_extendL2 hregion (flux column), hlocal,
    ae_all_iff.mpr (fun row : SpatialIndex => coeFn_extendL2 hregion (graph row.succ))]
      with point hpoint hlocalPoint hgradient
  by_cases hmember : point ∈ region
  · rw [hpoint, indicator_of_mem hmember, hlocalPoint hmember]
    apply Finset.sum_congr rfl
    intro row _
    rw [hgradient row, indicator_of_mem hmember]
  · rw [hpoint, indicator_of_notMem hmember]
    symm
    apply Finset.sum_eq_zero
    intro row _
    rw [hgradient row, indicator_of_notMem hmember, mul_zero]

theorem odd_matrix_localWeakSol_of_local_tests
    (normal : SpatialIndex) (radius : ℝ)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (operator : EllipticPdes.Sobolev.FullEllipticOp 3)
    (hprincipal : operator.a = reflectedMatrix normal matrix)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (graph : H1amb (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (source : L2D (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (hlocal : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal) test →
        (∑ column, ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal,
          (∑ row, matrix point row column * graph row.succ point) * partialD column test point) =
          ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal, source point * test point) :
    let region := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
    let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    LocalWeakSol (ball (0 : SpatialPoint) radius) operator.a operator.b operator.c
      (signedExtension normal (-1) (extendL2 hregion source))
      (oddScalar normal (extendL2 hregion (graph 0)))
      (oddGradient normal (fun direction => extendL2 hregion (graph direction.succ))) := by
  dsimp only
  classical
  let region := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
  let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let whole := ball (0 : SpatialPoint) radius
  have hpositive : ∀ point ∈ region, 0 < point normal := fun _ hpoint => hpoint.2
  have hentry (row column : SpatialIndex) :
      MemLp (fun point => matrix point row column) ∞ (volume.restrict region) := by
    have hoperator : MemLp (fun point => operator.a point row column) ∞ (volume.restrict region) :=
      memLp_top_of_bound (operator.measurable row column).aestronglyMeasurable operator.Λ
        ((ae_restrict_of_ae (operator.bdd row column)).mono fun point hpoint => by
          simpa only [Real.norm_eq_abs] using hpoint)
    apply hoperator.ae_eq
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    rw [hprincipal]
    exact signedExtension_of_nonneg normal _ _ hpoint.2.le
  have hfluxLp (column : SpatialIndex) :
      MemLp (fun point => ∑ row, matrix point row column * graph row.succ point)
        2 (volume.restrict region) :=
    memLp_finsetSum Finset.univ (fun row _ => (hentry row column).mul (Lp.memLp (graph row.succ)))
  let flux := fun column => (hfluxLp column).toLp
    (fun point => ∑ row, matrix point row column * graph row.succ point)
  have hflux (column : SpatialIndex) : (flux column : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      fun point => ∑ row, matrix point row column * graph row.succ point :=
    (hfluxLp column).coeFn_toLp
  have hlocalFlux : ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∑ column, ∫ point in region, flux column point * partialD column test point) =
        ∫ point in region, source point * test point := by
    intro test htest
    calc
      _ = ∑ column, ∫ point in region,
          (∑ row, matrix point row column * graph row.succ point) * partialD column test point := by
        apply Finset.sum_congr rfl
        intro column _
        apply integral_congr_ae
        filter_upwards [hflux column] with point hpoint
        rw [hpoint]
      _ = _ := hlocal test htest
  let derivative := oddGradient normal (fun direction => extendL2 hregion (graph direction.succ))
  have hderivativeLp (row : SpatialIndex) : MemLp (derivative row) 2 (volume.restrict whole) :=
    (oddGradient_memLp normal (fun direction => Lp.memLp (extendL2 hregion (graph direction.succ))) row).mono_measure
      Measure.restrict_le_self
  have hfluxReflected (column : SpatialIndex) :
      signedExtension normal (-reflectionSign normal column) (extendL2 hregion (flux column)) =ᵐ[volume]
        fun point => ∑ row, operator.a point row column * derivative row point := by
    have hextended := signedExtension_congr_ae normal (-reflectionSign normal column)
      (zeroExtended_matrix_flux_ae hregion matrix graph flux hflux column)
    filter_upwards [hextended,
      ae_all_iff.mpr (fun row : SpatialIndex => oddGradient_zeroExtension_signed_ae
        hregion normal hpositive graph row)] with point hpoint hgradient
    rw [hpoint]
    rw [← reflectedMatrix_mul_oddGradient normal matrix
      (fun row => (extendL2 hregion (graph row.succ) : SpatialPoint → ℝ)) point column]
    apply Finset.sum_congr rfl
    intro row _
    rw [hprincipal]
    rw [← hgradient row]
  intro test htest hsupport hsubset
  have htestFn : IsTestFn whole test := ⟨htest, hsupport, hsubset⟩
  have hweak := odd_flux_identity_of_local_L2_tests normal radius flux source hlocalFlux test htestFn
  have hterm (row column : SpatialIndex) : IntegrableOn
      (fun point => operator.a point row column * derivative row point * partialD column test point)
        whole volume := by
    have hcoefficient : MemLp (fun point => operator.a point row column) ∞ (volume.restrict whole) :=
      memLp_top_of_bound (operator.measurable row column).aestronglyMeasurable operator.Λ
        ((ae_restrict_of_ae (operator.bdd row column)).mono fun point hpoint => by
          simpa only [Real.norm_eq_abs] using hpoint)
    have hproduct : MemLp (fun point => operator.a point row column * derivative row point)
        2 (volume.restrict whole) := hcoefficient.mul (hderivativeLp row)
    exact hproduct.integrable_mul (htestFn.memLp_partialD column)
  have hfluxIntegral (column : SpatialIndex) :
      (∫ point, signedExtension normal (-reflectionSign normal column) (extendL2 hregion (flux column)) point *
        partialD column test point) =
      ∑ row, ∫ point in whole, operator.a point row column * derivative row point * partialD column test point := by
    calc
      _ = ∫ point, (∑ row, operator.a point row column * derivative row point) * partialD column test point := by
        apply integral_congr_ae
        filter_upwards [hfluxReflected column] with point hpoint
        rw [hpoint]
      _ = ∫ point in whole, (∑ row, operator.a point row column * derivative row point) *
          partialD column test point := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        have hnot : point ∉ tsupport test := fun hmember => hpoint (hsubset hmember)
        unfold partialD
        rw [fderiv_of_notMem_tsupport ℝ hnot]
        simp
      _ = _ := by
        simp_rw [Finset.sum_mul]
        exact integral_finsetSum _ (fun row _ => hterm row column)
  have hsourceIntegral :
      (∫ point, signedExtension normal (-1) (extendL2 hregion source) point * test point) =
        ∫ point in whole, signedExtension normal (-1) (extendL2 hregion source) point * test point := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro point hpoint
    rw [image_eq_zero_of_notMem_tsupport (fun hmember => hpoint (hsubset hmember)), mul_zero]
  change (∑ column, ∫ point,
      signedExtension normal (-reflectionSign normal column) (extendL2 hregion (flux column)) point *
        partialD column test point) =
    ∫ point, signedExtension normal (-1) (extendL2 hregion source) point * test point at hweak
  simp_rw [hfluxIntegral] at hweak
  rw [hsourceIntegral, Finset.sum_comm] at hweak
  simpa only [htransport, hzeroth, zero_mul, integral_zero, Finset.sum_const_zero, add_zero] using hweak

theorem odd_isLocalWeakSolution_of_H01
    (normal : SpatialIndex) (radius : ℝ)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (operator : EllipticPdes.Sobolev.FullEllipticOp 3)
    (hprincipal : operator.a = reflectedMatrix normal matrix)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (graph : H1amb (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (source : L2D (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (hlocal : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal) test →
        (∑ column, ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal,
          (∑ row, matrix point row column * graph row.succ point) * partialD column test point) =
          ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal, source point * test point) :
    let region := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
    let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    ∃ extension : H1amb (ball (0 : SpatialPoint) radius),
      ∃ extendedSource : L2D (ball (0 : SpatialPoint) radius),
        IsLocalWeakSolution operator (ball (0 : SpatialPoint) radius) extension extendedSource ∧
        ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          oddScalar normal (extendL2 hregion (graph 0))) ∧
        (∀ direction, (extension direction.succ : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
            oddGradient normal (fun index => extendL2 hregion (graph index.succ)) direction) ∧
        ((extendedSource : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          signedExtension normal (-1) (extendL2 hregion source)) := by
  let region := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
  let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let whole := ball (0 : SpatialPoint) radius
  let scalar := oddScalar normal (extendL2 hregion (graph 0))
  let derivative := oddGradient normal (fun direction => extendL2 hregion (graph direction.succ))
  let forcing := signedExtension normal (-1) (extendL2 hregion source)
  have hpositive : ∀ point ∈ region, 0 < point normal := fun _ hpoint => hpoint.2
  have hscalar : MemLp scalar 2 (volume.restrict whole) :=
    (oddScalar_memLp normal (Lp.memLp (extendL2 hregion (graph 0)))).mono_measure
      Measure.restrict_le_self
  have hderivative (direction : SpatialIndex) : MemLp (derivative direction) 2 (volume.restrict whole) :=
    (oddGradient_memLp normal (fun index => Lp.memLp (extendL2 hregion (graph index.succ))) direction).mono_measure
      Measure.restrict_le_self
  have hforcing : MemLp forcing 2 (volume.restrict whole) :=
    ((oddScalar_memLp normal (Lp.memLp (extendL2 hregion source))).ae_eq
      (oddScalar_zeroExtension_signed_ae hregion normal hpositive source)).mono_measure
        Measure.restrict_le_self
  have hweakGradient : HasWeakGradOn whole scalar derivative :=
    HasWeakGradOn.mono (subset_univ _) (oddExtension_hasWeakGradOn hregion hgraph normal)
  have hweakEquation : LocalWeakSol whole operator.a operator.b operator.c forcing scalar derivative :=
    odd_matrix_localWeakSol_of_local_tests normal radius matrix operator hprincipal htransport hzeroth
      graph source hlocal
  let extension : H1amb whole := WithLp.toLp 2
    (Fin.cons (hscalar.toLp scalar) (fun direction => (hderivative direction).toLp (derivative direction)))
  refine ⟨extension, hforcing.toLp forcing, ?_, ?_, ?_, hforcing.coeFn_toLp⟩
  · exact isLocalWeakSolution_of_localWeakSol operator hscalar hderivative hforcing hweakGradient hweakEquation
  · change (hscalar.toLp scalar : SpatialPoint → ℝ) =ᵐ[volume.restrict whole] scalar
    exact hscalar.coeFn_toLp
  · intro direction
    change ((hderivative direction).toLp (derivative direction) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict whole] derivative direction
    exact (hderivative direction).coeFn_toLp

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
