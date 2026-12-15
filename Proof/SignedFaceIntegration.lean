module
public import OddDirichletC1
public import JSPPenrose.HalfSpaceBoundaryFlux
public import WeakGradientPhysicalFlux
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.OuterFace
open MeasureTheory Set Filter Metric NeumannReflection FixedProfileJet
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open scoped Topology ContDiff

/-- A scalar reflected with any parity has the expected weak derivative in a
tangential direction. For the normal direction it suffices that the scalar's
two traces agree. A jump in its classical normal derivative is allowed. -/
theorem signed_partial_integral (k : SpatialIndex) (s : ℝ) (f t : SpatialPoint → ℝ)
    (hf : ContDiff ℝ 1 f) (hfK : HasCompactSupport f)
    (ht : ContDiff ℝ (⊤:ℕ∞) t) (htK : HasCompactSupport t)
    (face : k=0 → ∀ x : SpatialPoint, x 0=0 → f x=s*f x) :
    (∫ y, signedExtension 0 s f y*partialD k t y) =
      -∫ y, signedExtension 0 (s*reflectionSign 0 k) (partialD k f) y*t y := by
  let R := reflection (0:SpatialIndex)
  let p := s*reflectionSign 0 k
  let T := fun x => t x+p*t (R x)
  let F : SpatialPoint → CartesianPoint := fun x i => if i=k then f x else 0
  have hTc : ContDiff ℝ (⊤:ℕ∞) T := ht.add (contDiff_const.mul (ht.comp R.toContinuousLinearEquiv.contDiff))
  have hTK : HasCompactSupport T := htK.add ((htK.comp_homeomorph R.toHomeomorph).mul_left)
  have hFc : ContDiff ℝ 1 F := contDiff_pi.mpr fun i => by
    by_cases hi : i=k <;> simp [F,hi,hf,contDiff_const]
  have hdiv (x : SpatialPoint) : spatialDivergence F x=partialD k f x := by
    have he (v : SpatialPoint) (i : SpatialIndex) : (fderiv ℝ F x) v i=fderiv ℝ (fun y => F y i) x v := by
      rw [show fderiv ℝ F x = _ from fderiv_pi (fun i => (contDiff_pi.mp hFc i).differentiable one_ne_zero x)]
      rfl
    simp only [spatialDivergence,he]
    rw [Finset.sum_eq_single k]
    · simp only [F,ite_true]; rfl
    · intro i _ hi
      simp [F,hi]
    · simp
  have htest (x : SpatialPoint) : partialD k T x=partialD k t x+s*partialD k t (R x) := by
    have hR := partialDerivative_comp_reflection (ht.differentiable (by simp)) 0 k x
    have he := ((ht.differentiable (by simp) x).hasFDerivAt.add
      (((ht.comp R.toContinuousLinearEquiv.contDiff).differentiable (by simp) x).hasFDerivAt.const_mul p)).fderiv
    change fderiv ℝ T x (spatialDirection k) = _
    rw [show fderiv ℝ T x = _ from he]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change partialD k t x+p*NeumannReflection.partialDerivative k (fun y => t (reflection 0 y)) x=_
    rw [hR]
    change partialD k t x+p*(reflectionSign 0 k*partialD k t (R x))=_
    simp only [p,mul_assoc,←mul_assoc (reflectionSign 0 k),reflectionSign_mul_self,one_mul]
  have hbnd := HalfSpaceClassicalWeakForm.spatial_test_defect_eq_boundary_flux 0 F
    (fun x => -partialD k f x) T (hTc.of_le (by simp)) hTK
    (fun x _ _ => hFc.contDiffAt.contDiffWithinAt) (fun x _ _ => by simpa only [neg_neg] using hdiv x)
  have hz (v : Fin 2 → ℝ) : T (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 v) *
      F (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 v) 0 = 0 := by
    let x := HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 v
    have hx : x 0=0 := HalfSpaceClassicalWeakForm.spatialBoundaryPoint_normal _ _
    by_cases hk : k=0
    · subst k
      have h := face rfl x hx
      change (t x + (s*reflectionSign 0 0)*t (reflection 0 x))*(if (0:SpatialIndex)=0 then f x else 0)=0
      rw [reflection_fix_of_normal_zero 0 x hx]
      simp only [reflectionSign,ite_true,mul_neg_one]
      linear_combination t x * h
    · simp [F,Ne.symm hk]
  have hsum (x : SpatialPoint) : (∑ i, partialDerivative i T x*F x i) =
      f x*partialD k T x := by simp [F,partialD_eq_partialDerivative,mul_comm]
  have hfInt : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfK
  have hdfInt : Integrable (partialD k f) volume := (hf.continuous_partialD (by simp) k).integrable_of_hasCompactSupport (hfK.partialD k)
  have htder := hTc.continuous_partialD (by simp) k
  have hleft : IntegrableOn (fun x => f x*partialD k T x) (upperHalfSpace 0) volume := integrable_mul_test hfInt.integrableOn htder (hTK.partialD k)
  have hright : IntegrableOn (fun x => partialD k f x*T x) (upperHalfSpace 0) volume := integrable_mul_test hdfInt.integrableOn hTc.continuous hTK
  have hbil := hbnd.2.2
  simp_rw [hz,hsum,mul_neg,sub_neg_eq_add,show ∀ x, T x*partialD k f x=partialD k f x*T x from fun x => mul_comm ..] at hbil
  rw [integral_zero,neg_zero] at hbil
  change (∫ x in upperHalfSpace (0:SpatialIndex), f x*partialD k T x+partialD k f x*T x)=0 at hbil
  rw [integral_add hleft hright] at hbil
  rw [integral_signedExtension_mul 0 s hfInt.integrableOn (ht.continuous_partialD (by simp) k) (htK.partialD k),
    integral_signedExtension_mul 0 (s*reflectionSign 0 k) hdfInt.integrableOn ht.continuous htK]
  simpa only [htest,T,p] using eq_neg_iff_add_eq_zero.mpr hbil

end JSPPenrose.OuterFace
#print axioms JSPPenrose.OuterFace.signed_partial_integral
