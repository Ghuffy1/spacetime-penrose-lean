module

public import FourierValueEstimate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
open MeasureTheory Filter Metric Set TemperedDistribution
open scoped ENNReal SchwartzMap Laplacian LineDeriv
namespace JSPPenrose.ScreenedLaplacian

/-- The chart residual is extended by zero and the ellipticity coefficient by one. -/
def LocalResidualCorrection (I : Set Spatial) (axis : Spatial) (χ res : Spatial → ℝ) (ε : ℝ) : Prop :=
  ∃ (v g H : EnergySpace) (f : Spatial → ℂ),
    Continuous f ∧ (v : Spatial → ℂ) =ᵐ[volume] f ∧ (∀ x, ‖f x‖ ≤ ε) ∧
    MemSobolev 2 2 (v : 𝓢'(Spatial, ℂ)) ∧
    (v : 𝓢'(Spatial, ℂ)) - ((2*Real.pi)^2 : ℝ)⁻¹ • Δ (v : 𝓢'(Spatial, ℂ)) = (g : 𝓢'(Spatial, ℂ)) ∧
    (H : 𝓢'(Spatial, ℂ)) = ((2*Real.pi)^2 : ℝ)⁻¹ • (∂_{axis} (∂_{axis} (v : 𝓢'(Spatial, ℂ)))) ∧
    (∀ᵐ x ∂volume, g x + Complex.ofReal (I.indicator (fun z => (1-χ z : ℝ)) x) * H x =
      I.indicator (fun z => (res z : ℂ)) x)

theorem unit_axis_basis {d : Spatial} (hd : ‖d‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Spatial, b 0 = d := by
  let s : Set (Fin 3) := {0}
  let v : Fin 3 → Spatial := fun _ => d
  have ho : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simp [v,s,Set.domRestrict,hd,real_inner_self_eq_norm_sq]
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by norm_num [Spatial] : Module.finrank ℝ Spatial = Fintype.card (Fin 3))
  exact ⟨b,hb 0 (by simp [s])⟩

theorem small_squared_residual_correction {ℓ ε : ℝ} (hℓ : 0<ℓ) (hℓ1 : ℓ≤1) (hε : 0<ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ (I : Set Spatial) (_ : MeasurableSet I)
      (d : Spatial) (_ : ‖d‖=1) (χ res : Spatial → ℝ)
      (_ : AEStronglyMeasurable χ (volume.restrict I)) (_ : ∀ y∈I, ℓ≤χ y ∧ χ y≤1)
      (_ : MemLp res 2 (volume.restrict I)) (_ : (∫ y in I, res y^2) ≤ ξ),
      LocalResidualCorrection I d χ res ε := by
  classical
  obtain ⟨C,hC,hsolve⟩ := exists_continuous_axial_correction
  let t := ε*ℓ/(C+1)
  have ht : 0<t := div_pos (mul_pos hε hℓ) (by linarith)
  refine ⟨t^2,sq_pos_of_pos ht,?_⟩
  intro I hi d hd χ res hm hχ hmem hsmall
  let k := I.indicator (fun z => 1 - χ z)
  let coeff := fun z => 1 - k z
  have hkm : AEStronglyMeasurable k volume :=
    (aestronglyMeasurable_indicator_iff hi).2 (aestronglyMeasurable_const.sub hm)
  have hcm : AEStronglyMeasurable coeff volume := aestronglyMeasurable_const.sub hkm
  have hcr : ∀ᵐ x ∂volume, ℓ ≤ coeff x ∧ coeff x ≤ 1 := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ I
    · simpa [coeff,k,Set.indicator_of_mem hx] using hχ x hx
    · simp [coeff,k,Set.indicator_of_notMem hx,hℓ1]
  let ext := I.indicator (fun z => (res z : ℂ))
  have hrC : MemLp (fun z => (res z : ℂ)) 2 (volume.restrict I) := hmem.ofReal
  have hext : MemLp ext 2 volume := (memLp_indicator_iff_restrict hi.nullMeasurableSet).2 hrC
  let source : EnergySpace := hext.toLp ext
  have hn : ‖source‖ ≤ t := by
    rw [show ‖source‖ = lpNorm (fun z => (res z : ℂ)) 2 (volume.restrict I) by
      rw [Lp.norm_toLp, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hi.nullMeasurableSet]]
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hrC.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).2 ⟨ht.le,hsmall⟩
  obtain ⟨basis,haxis⟩ := unit_axis_basis hd
  obtain ⟨v,g,H,f,hc,hae,hpt,hSob,heq,hh,hr,_⟩ := hsolve basis 0 ℓ hℓ hℓ1 coeff hcm hcr source
  have hfinal : C * (‖source‖ / ℓ) ≤ ε := by
    have ht' : t*(C+1) = ε*ℓ := div_mul_cancel₀ _ (by linarith)
    rw [← mul_div_assoc, div_le_iff₀ hℓ]
    nlinarith only [mul_le_mul_of_nonneg_left hn hC,ht',ht]
  refine ⟨v,g,H 0 0,f,hc,hae,fun x => (hpt x).trans hfinal,hSob,heq,?_,?_⟩
  · simpa only [haxis] using hh 0 0
  · filter_upwards [hr,hext.coeFn_toLp] with x hx hs
    change g x + (1 - ((1 - k x : ℝ) : ℂ)) * H 0 0 x = source x at hx
    simpa [k,ext,source,Complex.ofReal_sub] using hx.trans hs

end JSPPenrose.ScreenedLaplacian
