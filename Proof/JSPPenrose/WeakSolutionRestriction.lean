module

public import JSPPenrose.ScalarInteriorH2
public import EllipticPdes.Regularity.Interior.Support

/-!
Restrict actual weak derivatives and a local weak equation to a smaller
measurable set. The restricted L2 fields retain their norm bounds and
their representative identities. Tests have compact support in the
smaller set.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose

open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {dimension : ℕ} {region smaller : Set (EuclideanSpace ℝ (Fin dimension))}

theorem norm_restrictL2_extendL2_le (hregion : MeasurableSet region) (function : L2D region) :
    ‖restrictL2 (Ω := smaller) (extendL2 hregion function)‖ ≤ ‖function‖ := by
  exact (norm_restrictL2_le _).trans_eq (norm_extendL2 hregion function)

theorem integral_restrictL2_mul_test
    (hregion : MeasurableSet region) (hsmaller : MeasurableSet smaller)
    (hsubset : smaller ⊆ region) (function : L2D region)
    (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (hsupport : tsupport test ⊆ smaller) :
    (∫ point in smaller, restrictL2 (Ω := smaller) (extendL2 hregion function) point * test point) =
      ∫ point in region, function point * test point := by
  have hequal := coeFn_restrictL2_extendL2_of_subset hregion hsmaller hsubset function
  rw [integral_congr_ae (hequal.mono fun point hpoint => by rw [hpoint])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsupport h)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset (hsupport h))), mul_zero])]

theorem hasWeakDerivOn_restrictL2
    (hregion : MeasurableSet region) (hsmaller : MeasurableSet smaller)
    (hsubset : smaller ⊆ region) (direction : Fin dimension)
    {function derivative : L2D region}
    (hderivative : HasWeakDerivOn region direction function derivative) :
    HasWeakDerivOn smaller direction
      (restrictL2 (Ω := smaller) (extendL2 hregion function))
      (restrictL2 (Ω := smaller) (extendL2 hregion derivative)) := by
  intro test htest hsupport htarget
  rw [integral_restrictL2_mul_test hregion hsmaller hsubset function (partialD direction test)
    ((tsupport_partialD_subset direction test).trans htarget),
    integral_restrictL2_mul_test hregion hsmaller hsubset derivative test htarget]
  exact hderivative test htest hsupport (htarget.trans hsubset)

theorem localWeakSol_restrictL2
    (hregion : MeasurableSet region) (hsmaller : MeasurableSet smaller)
    (hsubset : smaller ⊆ region) (operator : FullEllipticOp dimension)
    (function source : L2D region) (gradient : Fin dimension → L2D region)
    (hsolution : LocalWeakSol region operator.a operator.b operator.c source function
      (fun index => gradient index)) :
    LocalWeakSol smaller operator.a operator.b operator.c
      (restrictL2 (Ω := smaller) (extendL2 hregion source))
      (restrictL2 (Ω := smaller) (extendL2 hregion function))
      (fun index => restrictL2 (Ω := smaller) (extendL2 hregion (gradient index))) := by
  intro test htest hsupport htarget
  have hgradient (index : Fin dimension) :=
    coeFn_restrictL2_extendL2_of_subset hregion hsmaller hsubset (gradient index)
  have hfunction := coeFn_restrictL2_extendL2_of_subset hregion hsmaller hsubset function
  have hprincipal (row column : Fin dimension) :
      (∫ point in smaller, operator.a point row column *
          restrictL2 (Ω := smaller) (extendL2 hregion (gradient row)) point * partialD column test point) =
        ∫ point in region, operator.a point row column * gradient row point * partialD column test point := by
    rw [integral_congr_ae ((hgradient row).mono fun point hpoint => by rw [hpoint])]
    have hpartialSupport := (tsupport_partialD_subset column test).trans htarget
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hpartialSupport h)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset (hpartialSupport h))), mul_zero])]
  have htransport (index : Fin dimension) :
      (∫ point in smaller, operator.b point index *
          restrictL2 (Ω := smaller) (extendL2 hregion (gradient index)) point * test point) =
        ∫ point in region, operator.b point index * gradient index point * test point := by
    rw [integral_congr_ae ((hgradient index).mono fun point hpoint => by rw [hpoint])]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (htarget h)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset (htarget h))), mul_zero])]
  have hzeroth : (∫ point in smaller, operator.c point *
      restrictL2 (Ω := smaller) (extendL2 hregion function) point * test point) =
      ∫ point in region, operator.c point * function point * test point := by
    rw [integral_congr_ae (hfunction.mono fun point hpoint => by rw [hpoint])]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (htarget h)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset (htarget h))), mul_zero])]
  change (∑ row, ∑ column, ∫ point in smaller, operator.a point row column *
      restrictL2 (Ω := smaller) (extendL2 hregion (gradient row)) point * partialD column test point) +
    (∑ index, ∫ point in smaller, operator.b point index *
      restrictL2 (Ω := smaller) (extendL2 hregion (gradient index)) point * test point) +
    (∫ point in smaller, operator.c point *
      restrictL2 (Ω := smaller) (extendL2 hregion function) point * test point) =
    ∫ point in smaller, restrictL2 (Ω := smaller) (extendL2 hregion source) point * test point
  simp_rw [hprincipal, htransport, hzeroth,
    integral_restrictL2_mul_test hregion hsmaller hsubset source test htarget]
  exact hsolution test htest hsupport (htarget.trans hsubset)

end JSPPenrose
