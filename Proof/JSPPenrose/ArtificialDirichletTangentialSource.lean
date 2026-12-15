module

public import JSPPenrose.ArtificialDirichletWeakSolution

/-!
Tangential weak derivatives commute with odd reflection of upper-half-ball
L2 data. The argument uses the local flux identity with a single nonzero
component. Upper source values may be nonzero on the flat face.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

theorem odd_tangential_integral_identity
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal) (radius : ℝ)
    (function derivative : L2D (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (hderivative : HasWeakDerivOn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal)
      direction function derivative)
    (test : SpatialPoint → ℝ) (htest : IsTestFn (ball (0 : SpatialPoint) radius) test) :
    let region := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
    let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    (∫ point, signedExtension normal (-1) (extendL2 hregion function) point * partialD direction test point) =
      -(∫ point, signedExtension normal (-1) (extendL2 hregion derivative) point * test point) := by
  classical
  let region := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
  let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let flux := fun column : SpatialIndex => if column = direction then function else (0 : L2D region)
  have hlocal : ∀ other : SpatialPoint → ℝ, IsTestFn region other →
      (∑ column, ∫ point in region, flux column point * partialD column other point) =
        ∫ point in region, (-derivative) point * other point := by
    intro other hother
    have hsum : (∑ column, ∫ point in region, flux column point * partialD column other point) =
        ∫ point in region, function point * partialD direction other point := by
      rw [Finset.sum_eq_single direction]
      · simp only [flux, if_pos rfl]
      · intro column _hcolumn hne
        simp only [flux, if_neg hne]
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict region)] with point hpoint
        rw [hpoint, Pi.zero_apply, zero_mul]
      · simp
    rw [hsum, hderivative other hother.1 hother.2.1 hother.2.2, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg derivative] with point hpoint
    rw [hpoint, Pi.neg_apply, neg_mul]
  have hweak := odd_flux_identity_of_local_L2_tests normal radius flux (-derivative) hlocal test htest
  have hsign : reflectionSign normal direction = 1 := by simp only [reflectionSign, if_neg hdirection]
  have hsum :
      (∑ column, ∫ point, signedExtension normal (-reflectionSign normal column)
        (extendL2 hregion (flux column)) point * partialD column test point) =
      ∫ point, signedExtension normal (-1) (extendL2 hregion function) point * partialD direction test point := by
    rw [Finset.sum_eq_single direction]
    · simp only [flux, if_pos rfl, hsign]
    · intro column _hcolumn hne
      have hextended : (extendL2 hregion (flux column) : SpatialPoint → ℝ) =ᵐ[volume] 0 := by
        rw [show flux column = 0 from if_neg hne, map_zero]
        exact Lp.coeFn_zero ℝ 2 volume
      have hreflected := signedExtension_congr_ae normal (-reflectionSign normal column) hextended
      apply integral_eq_zero_of_ae
      filter_upwards [hreflected] with point hpoint
      rw [hpoint]
      simp only [signedExtension, Pi.zero_apply, mul_zero, ite_self, zero_mul]
    · simp
  have hnegative : (∫ point, signedExtension normal (-1) (extendL2 hregion (-derivative)) point * test point) =
      -(∫ point, signedExtension normal (-1) (extendL2 hregion derivative) point * test point) := by
    have hextended : (extendL2 hregion (-derivative) : SpatialPoint → ℝ) =ᵐ[volume]
        fun point => -extendL2 hregion derivative point := by
      rw [map_neg]
      exact Lp.coeFn_neg (extendL2 hregion derivative)
    have hreflected := signedExtension_congr_ae normal (-1) hextended
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hreflected] with point hpoint
    rw [hpoint]
    by_cases hnormal : 0 ≤ point normal
    · rw [signedExtension_of_nonneg normal (-1) _ hnormal,
        signedExtension_of_nonneg normal (-1) _ hnormal, neg_mul]
    · rw [signedExtension_of_neg normal (-1) _ (lt_of_not_ge hnormal),
        signedExtension_of_neg normal (-1) _ (lt_of_not_ge hnormal)]
      ring
  dsimp only at hweak
  rw [hsum, hnegative] at hweak
  exact hweak

theorem exists_odd_tangential_weakDerivative
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal) (radius : ℝ)
    (function derivative : L2D (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (hderivative : HasWeakDerivOn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal)
      direction function derivative) :
    let region := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
    let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    ∃ extendedFunction extendedDerivative : L2D (ball (0 : SpatialPoint) radius),
      HasWeakDerivOn (ball (0 : SpatialPoint) radius) direction extendedFunction extendedDerivative ∧
      ((extendedFunction : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
        signedExtension normal (-1) (extendL2 hregion function)) ∧
      ((extendedDerivative : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
        signedExtension normal (-1) (extendL2 hregion derivative)) := by
  let region := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
  let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let whole := ball (0 : SpatialPoint) radius
  have hpositive : ∀ point ∈ region, 0 < point normal := fun _ hpoint => hpoint.2
  have hoddLp (value : L2D region) :
      MemLp (signedExtension normal (-1) (extendL2 hregion value)) 2 (volume.restrict whole) :=
    ((oddScalar_memLp normal (Lp.memLp (extendL2 hregion value))).ae_eq
      (oddScalar_zeroExtension_signed_ae hregion normal hpositive value)).mono_measure
        Measure.restrict_le_self
  let extendedFunction := (hoddLp function).toLp (signedExtension normal (-1) (extendL2 hregion function))
  let extendedDerivative := (hoddLp derivative).toLp (signedExtension normal (-1) (extendL2 hregion derivative))
  have hfunctionAE : (extendedFunction : SpatialPoint → ℝ) =ᵐ[volume.restrict whole]
      signedExtension normal (-1) (extendL2 hregion function) := (hoddLp function).coeFn_toLp
  have hderivativeAE : (extendedDerivative : SpatialPoint → ℝ) =ᵐ[volume.restrict whole]
      signedExtension normal (-1) (extendL2 hregion derivative) := (hoddLp derivative).coeFn_toLp
  refine ⟨extendedFunction, extendedDerivative, ?_, hfunctionAE, hderivativeAE⟩
  intro test htest hsupport hsubset
  have hwhole := odd_tangential_integral_identity normal direction hdirection radius function derivative hderivative
    test ⟨htest, hsupport, hsubset⟩
  have hfunctionIntegral :
      (∫ point in whole, extendedFunction point * partialD direction test point) =
        ∫ point, signedExtension normal (-1) (extendL2 hregion function) point * partialD direction test point := by
    calc
      _ = ∫ point in whole, signedExtension normal (-1) (extendL2 hregion function) point *
          partialD direction test point := by
        apply integral_congr_ae
        filter_upwards [hfunctionAE] with point hpoint
        rw [hpoint]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        have hnot : point ∉ tsupport test := fun hmember => hpoint (hsubset hmember)
        unfold partialD
        rw [fderiv_of_notMem_tsupport ℝ hnot]
        simp
  have hderivativeIntegral :
      (∫ point in whole, extendedDerivative point * test point) =
        ∫ point, signedExtension normal (-1) (extendL2 hregion derivative) point * test point := by
    calc
      _ = ∫ point in whole, signedExtension normal (-1) (extendL2 hregion derivative) point * test point := by
        apply integral_congr_ae
        filter_upwards [hderivativeAE] with point hpoint
        rw [hpoint]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        rw [image_eq_zero_of_notMem_tsupport (fun hmember => hpoint (hsubset hmember)), mul_zero]
  rw [hfunctionIntegral, hderivativeIntegral]
  exact hwhole

theorem exists_tangential_weakDerivative_of_odd_source
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal) (radius : ℝ)
    (source sourceDerivative : L2D (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (hderivative : HasWeakDerivOn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal)
      direction source sourceDerivative)
    (extendedSource : L2D (ball (0 : SpatialPoint) radius))
    (hsource : (extendedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
        signedExtension normal (-1)
          (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) source)) :
    ∃ extendedDerivative : L2D (ball (0 : SpatialPoint) radius),
      HasWeakDerivOn (ball (0 : SpatialPoint) radius) direction extendedSource extendedDerivative ∧
      ((extendedDerivative : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          signedExtension normal (-1)
            (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) sourceDerivative)) := by
  obtain ⟨constructedSource, extendedDerivative, hweak, hconstructed, hrepr⟩ :=
    exists_odd_tangential_weakDerivative normal direction hdirection radius source sourceDerivative hderivative
  have hequal : constructedSource = extendedSource := Lp.ext (hconstructed.trans hsource.symm)
  exact ⟨extendedDerivative, hequal ▸ hweak, hrepr⟩

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
