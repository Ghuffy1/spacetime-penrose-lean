module

public import JSPPenrose.LocalW12Dilation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
An invertible linear change of independent variables preserves the local
W12 graph. The volume multiplier is derived from the determinant and is
used in the original weak test identity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def linearAffineHomeomorph (linear : E ≃L[ℝ] E) (center : E) : E ≃ₜ E :=
  linear.toHomeomorph.trans (Homeomorph.addRight center)

theorem linearAffineHomeomorph_apply (linear : E ≃L[ℝ] E) (center point : E) :
    linearAffineHomeomorph linear center point = linear point + center := rfl

theorem linearAffineHomeomorph_inverse (linear : E ≃L[ℝ] E) (center point : E) :
    (linearAffineHomeomorph linear center).symm point = linear.symm (point - center) := by
  change linear.symm (point + -center) = linear.symm (point - center)
  rw [sub_eq_add_neg]

theorem map_linearAffineHomeomorph (linear : E ≃L[ℝ] E) (center : E) :
    (volume : Measure E).map (linearAffineHomeomorph linear center) =
      ENNReal.ofReal |(LinearMap.det (linear : E →ₗ[ℝ] E))⁻¹| • volume := by
  have hdet : LinearMap.det (linear : E →ₗ[ℝ] E) ≠ 0 :=
    linear.toLinearEquiv.isUnit_det'.ne_zero
  have hlinear : (volume : Measure E).map (linear : E → E) =
      ENNReal.ofReal |(LinearMap.det (linear : E →ₗ[ℝ] E))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hmaps : (volume : Measure E).map (linearAffineHomeomorph linear center) =
      ((volume : Measure E).map (linear : E → E)).map (fun point => point + center) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmaps, hlinear, Measure.map_smul _ (by fun_prop),
    (measurePreserving_add_right volume center).map_eq]

theorem map_restrict_linearAffineHomeomorph (linear : E ≃L[ℝ] E) (center : E)
    (region : Set E) :
    ((volume : Measure E).restrict region).map (linearAffineHomeomorph linear center) =
      ENNReal.ofReal |(LinearMap.det (linear : E →ₗ[ℝ] E))⁻¹| •
        volume.restrict (linearAffineHomeomorph linear center '' region) := by
  let transform := (linearAffineHomeomorph linear center).toMeasurableEquiv
  have hrestrict := transform.restrict_map volume (transform '' region)
  rw [Set.preimage_image_eq _ transform.injective] at hrestrict
  change ((volume : Measure E).map (linearAffineHomeomorph linear center)).restrict
    (linearAffineHomeomorph linear center '' region) =
      ((volume : Measure E).restrict region).map (linearAffineHomeomorph linear center) at hrestrict
  rw [← hrestrict, map_linearAffineHomeomorph, Measure.restrict_smul]

theorem setIntegral_comp_linearAffineHomeomorph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (linear : E ≃L[ℝ] E) (center : E) (region : Set E) (function : E → F) :
    (∫ point in region, function (linearAffineHomeomorph linear center point)) =
      |(LinearMap.det (linear : E →ₗ[ℝ] E))⁻¹| •
        ∫ point in linearAffineHomeomorph linear center '' region, function point := by
  change (∫ point, function ((linearAffineHomeomorph linear center).toMeasurableEquiv point)
    ∂volume.restrict region) = _
  rw [← integral_map_equiv (linearAffineHomeomorph linear center).toMeasurableEquiv function]
  change (∫ point, function point ∂Measure.map (linearAffineHomeomorph linear center)
    (volume.restrict region)) = _
  rw [map_restrict_linearAffineHomeomorph, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)]

theorem memLp_comp_linearAffineHomeomorph
    {F : Type*} [NormedAddCommGroup F]
    (linear : E ≃L[ℝ] E) (center : E) (region : Set E)
    {function : E → F} {exponent : ℝ≥0∞}
    (hfunction : MemLp function exponent
      (volume.restrict (linearAffineHomeomorph linear center '' region))) :
    MemLp (function ∘ linearAffineHomeomorph linear center) exponent
      (volume.restrict region) := by
  apply (linearAffineHomeomorph linear center).toMeasurableEquiv.memLp_map_measure_iff.mp
  change MemLp function exponent
    (Measure.map (linearAffineHomeomorph linear center) (volume.restrict region))
  rw [map_restrict_linearAffineHomeomorph]
  exact hfunction.smul_measure ENNReal.ofReal_ne_top

theorem hasWeakDerivAlong_comp_linearAffine
    (linear : E ≃L[ℝ] E) (center : E) (region : Set E)
    {direction : E} {value derivative : E → ℝ}
    (hweak : HasWeakDerivAlong volume (linear direction)
      (linearAffineHomeomorph linear center '' region) value derivative) :
    HasWeakDerivAlong volume direction region
      (value ∘ linearAffineHomeomorph linear center)
      (derivative ∘ linearAffineHomeomorph linear center) := by
  intro test hsmooth hcompact hsupport
  let transform := linearAffineHomeomorph linear center
  let pulled := test ∘ transform.symm
  have hinverseFunction : (transform.symm : E → E) =
      (fun point => linear.symm (point - center)) :=
    funext (linearAffineHomeomorph_inverse linear center)
  have hinverse (point : E) : HasFDerivAt transform.symm (linear.symm : E →L[ℝ] E) point := by
    rw [hinverseFunction]
    exact (linear.symm.hasFDerivAt.comp point ((hasFDerivAt_id point).sub_const center)).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hpulledSmooth : ContDiff ℝ (⊤ : ℕ∞) pulled := by
    change ContDiff ℝ (⊤ : ℕ∞) (test ∘ transform.symm)
    rw [hinverseFunction]
    exact hsmooth.comp (linear.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have hpulledCompact : HasCompactSupport pulled := hcompact.comp_homeomorph transform.symm
  have hpulledSupport : tsupport pulled ⊆ transform '' region := by
    rw [tsupport_comp_homeomorph]
    intro point hpoint
    exact ⟨transform.symm point, hsupport hpoint, transform.apply_symm_apply point⟩
  have hderivative (point : E) :
      fderiv ℝ pulled point (linear direction) =
        fderiv ℝ test (transform.symm point) direction := by
    rw [((hsmooth.differentiable (by simp) _).hasFDerivAt.comp point (hinverse point)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have horiginal := hweak pulled hpulledSmooth hpulledCompact hpulledSupport
  have hleft :
      (∫ point in region, value (transform point) * fderiv ℝ test point direction) =
        |(LinearMap.det (linear : E →ₗ[ℝ] E))⁻¹| *
          ∫ point in transform '' region, value point * fderiv ℝ pulled point (linear direction) := by
    have hequal : (fun point => value (transform point) * fderiv ℝ test point direction) =
        (fun point => value point * fderiv ℝ pulled point (linear direction)) ∘ transform := by
      funext point
      simp only [Function.comp_apply, hderivative, transform.symm_apply_apply]
    rw [hequal]
    change (∫ point in region, value (linearAffineHomeomorph linear center point) *
      fderiv ℝ pulled (linearAffineHomeomorph linear center point) (linear direction)) =
        |(LinearMap.det (linear : E →ₗ[ℝ] E))⁻¹| *
          ∫ point in linearAffineHomeomorph linear center '' region,
            value point * fderiv ℝ pulled point (linear direction)
    simpa only [smul_eq_mul] using setIntegral_comp_linearAffineHomeomorph linear center region
      (fun point => value point * fderiv ℝ pulled point (linear direction))
  have hright : (∫ point in region, derivative (transform point) * test point) =
      |(LinearMap.det (linear : E →ₗ[ℝ] E))⁻¹| *
        ∫ point in transform '' region, derivative point * pulled point := by
    have hequal : (fun point => derivative (transform point) * test point) =
        (fun point => derivative point * pulled point) ∘ transform := by
      funext point
      simp only [Function.comp_apply, pulled, transform.symm_apply_apply]
    rw [hequal]
    change (∫ point in region, derivative (linearAffineHomeomorph linear center point) *
      pulled (linearAffineHomeomorph linear center point)) =
        |(LinearMap.det (linear : E →ₗ[ℝ] E))⁻¹| *
          ∫ point in linearAffineHomeomorph linear center '' region, derivative point * pulled point
    simpa only [smul_eq_mul] using setIntegral_comp_linearAffineHomeomorph linear center region
      (fun point => derivative point * pulled point)
  change (∫ point in region, value (transform point) * fderiv ℝ test point direction) =
    -(∫ point in region, derivative (transform point) * test point)
  rw [hleft, hright, horiginal]
  ring

namespace NonlinearEvans

theorem exists_linear_affine_weak_graph
    {dimension : ℕ}
    (linear : EuclideanSpace ℝ (Fin dimension) ≃L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (center : EuclideanSpace ℝ (Fin dimension))
    (region : Set (EuclideanSpace ℝ (Fin dimension))) (hregion : IsOpen region)
    (graph : H1amb (linearAffineHomeomorph linear center '' region))
    (hgraph : graph ∈ W12 (linearAffineHomeomorph linear center '' region)) :
    ∃ transformed : H1amb region, transformed ∈ W12 region ∧
      (transformed 0 : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict region]
        (fun point => graph 0 (linear point + center)) ∧
      ∀ index, (transformed index.succ : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region]
          (fun point => ∑ other : Fin dimension,
            (linear (EuclideanSpace.single index 1)) other * graph other.succ (linear point + center)) := by
  classical
  let transform := linearAffineHomeomorph linear center
  let value := fun point => graph 0 (transform point)
  let derivative := fun index point => ∑ other : Fin dimension,
    (linear (EuclideanSpace.single index 1)) other * graph other.succ (transform point)
  have hvalue : MemLp value 2 (volume.restrict region) :=
    memLp_comp_linearAffineHomeomorph linear center region (Lp.memLp (graph 0))
  have hderivative (index : Fin dimension) : MemLp (derivative index) 2 (volume.restrict region) := by
    simpa [derivative] using
      (memLp_finsetSum Finset.univ (fun other _ =>
        (memLp_comp_linearAffineHomeomorph linear center region
          (Lp.memLp (graph other.succ))).const_mul (linear (EuclideanSpace.single index 1) other)))
  have hopen : IsOpen (transform '' region) := transform.isOpenMap region hregion
  have hvalueLocal : LocallyIntegrableOn (graph 0) (transform '' region) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp (graph 0)).locallyIntegrable one_le_two)
  have hderivativeLocal (index : Fin dimension) :
      LocallyIntegrableOn (graph index.succ) (transform '' region) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp (graph index.succ)).locallyIntegrable one_le_two)
  have hfrechet := (hasWeakGradOn_iff_hasWeakFDerivOn hopen hvalueLocal hderivativeLocal).mp
    (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph)
  have hweak : HasWeakGradOn region value derivative := by
    apply hasWeakGradOn_iff.mpr
    intro index
    have horiginal := hfrechet (linear (EuclideanSpace.single index 1))
    have halong := (hasWeakDerivAlong_iff_hasWeakLineDerivOn hopen hvalueLocal
      horiginal.locallyIntegrableOn).mpr horiginal
    have hpulled := hasWeakDerivAlong_comp_linearAffine linear center region halong
    have hevaluation (point : EuclideanSpace ℝ (Fin dimension)) :
        gradCLM (fun other point => graph other.succ point) (transform point)
            (linear (EuclideanSpace.single index 1)) = derivative index point := by
      simp [gradCLM, derivative, mul_comm]
    change HasWeakDerivAlong volume (EuclideanSpace.single index 1) region value
      (fun point => gradCLM (fun other point => graph other.succ point) (transform point)
        (linear (EuclideanSpace.single index 1))) at hpulled
    simpa only [hevaluation] using hpulled
  let transformed : H1amb region := WithLp.toLp 2
    (Fin.cons (hvalue.toLp value) (fun index => (hderivative index).toLp (derivative index)))
  refine ⟨transformed, EllipticPdes.Extension.mem_W12_of_hasWeakGradOn hvalue hderivative hweak, ?_, ?_⟩
  · exact hvalue.coeFn_toLp
  · intro index
    exact (hderivative index).coeFn_toLp

end NonlinearEvans

end

end JSPPenrose
