module
public import JSPPenrose.C2MorreyBound

/-! The positive-side Hessian energy controls each derivative even on the plane.
A tangent unit ball gives a Morrey bound whose integration sees only the
physical side. Continuity gives the estimate at the touching point. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Set Metric Filter LocalLpFreezing EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ENNReal NNReal Topology ContDiff

private theorem derivative_on_closed_unit_ball :
    ∃ C : ℝ≥0, ∀ (u : SpatialPoint → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
    ∀ m T : ℝ, (∀ y ∈ ball (0:SpatialPoint) 1, |u y| ≤ m) →
      (∫ y in ball (0:SpatialPoint) 1, ‖iteratedFDeriv ℝ 2 u y‖^(4:ℕ)) ≤ T →
      ∀ j : SpatialIndex, ∀ y ∈ closedBall (0:SpatialPoint) 1, |partialD j u y| ≤ 4*m+C*(1+T) := by
  obtain ⟨A,hA⟩ := exists_partial_at_origin_c2
  obtain ⟨B,hB⟩ := Embedding.exists_holderOnWith_of_hasWeakFDerivOn (E:=SpatialPoint) (F:=ℝ)
    (μ:=volume) (d:=3) (p:=4) finrank_euclideanSpace_fin (by decide) (by norm_num) 0 (r:=1) (by norm_num)
  refine ⟨A+B,?_⟩
  intro u hu hc m T hm hT j
  let U := ball (0:SpatialPoint) 1
  let μ := (volume : Measure SpatialPoint).restrict U
  let v := partialD j u
  have hv : ContDiff ℝ 1 v := (hu.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hvc : HasCompactSupport v := hasCompactSupport_partialD hc j
  have hdv := hv.continuous_fderiv one_ne_zero
  have hdm := (hdv.memLp_of_hasCompactSupport (μ:=volume) (p:=ENNReal.ofReal 4) (hvc.fderiv (𝕜:=ℝ))).restrict U
  obtain ⟨rep,hrep,hh⟩ := hB v (fderiv ℝ v)
    (hv.continuous.integrable_of_hasCompactSupport hvc).integrableOn hdm (hasWeakFDerivOn_fderiv hv.contDiffOn)
  have heq := Measure.eqOn_open_of_ae_eq hrep isOpen_ball
    (hh.continuousOn (by norm_num [Embedding.morreyExponent])) hv.continuous.continuousOn
  have hH := hu.continuous_iteratedFDeriv (m:=2) le_rfl
  have hhmem := (hH.memLp_of_hasCompactSupport (μ:=volume) (p:=4) (hc.iteratedFDeriv (𝕜:=ℝ) 2)).restrict U
  have hLP := lpNorm_four_pow (μ:=μ) (f:=iteratedFDeriv ℝ 2 u) hH.aestronglyMeasurable
  have hhL : lpNorm (iteratedFDeriv ℝ 2 u) 4 μ ≤ 1+T := by
    have ht0 : 0 ≤ T := (integral_nonneg (fun _ => by positivity)).trans hT
    by_cases h : lpNorm (iteratedFDeriv ℝ 2 u) 4 μ ≤ 1
    · linarith
    · have hpow := pow_le_pow_right₀ (le_of_not_ge h) (show 1 ≤ 4 by decide)
      rw [pow_one,hLP] at hpow
      linarith only [hpow,hT]
  have hL : (eLpNorm (fderiv ℝ v) 4 μ).toReal ≤ 1+T :=
    (ENNReal.toReal_mono hhmem.eLpNorm_ne_top (eLpNorm_mono (p:=4) hdv.aestronglyMeasurable
      (fun y => partial_gradient_norm_le hu j y))).trans hhL
  have hzero := hA j u hu hc 0 m (fun y hy => by simpa only [sub_zero] using hm y hy)
  have hz : (0:SpatialPoint) ∈ U := mem_ball_self (by norm_num)
  let N := 4*m+((A+B:ℝ≥0):ℝ)*(1+T)
  have hclosed : IsClosed {y : SpatialPoint | |v y| ≤ N} := isClosed_le hv.continuous.abs continuous_const
  have hinn : U ⊆ {y : SpatialPoint | |v y| ≤ N} := by
    intro y hy
    have hd := hh.dist_le_of_le hy hz (show dist y 0 ≤ 1 from (mem_ball.mp hy).le)
    rw [heq hy,heq hz] at hd
    norm_num only [ENNReal.ofReal_ofNat] at hd
    simp only [Real.dist_eq,Real.one_rpow,mul_one,NNReal.coe_mul,ENNReal.coe_toNNReal_eq_toReal] at hd
    have ht := (abs_add_le (v y-v 0) (v 0))
    rw [sub_add_cancel] at ht
    change |v y| ≤ 4*m+((A+B:ℝ≥0):ℝ)*(1+T)
    change |v 0| ≤ 4*m+(A:ℝ)*(eLpNorm (fderiv ℝ v) 4 μ).toReal at hzero
    change |v y-v 0| ≤ (B:ℝ)*(eLpNorm (fderiv ℝ v) 4 μ).toReal at hd
    rw [NNReal.coe_add]
    linarith only [ht,hd,hzero,mul_le_mul_of_nonneg_left hL A.coe_nonneg,mul_le_mul_of_nonneg_left hL B.coe_nonneg]
  have hclosure := closure_minimal hinn hclosed
  rw [show closure U = closedBall 0 1 from closure_ball _ (by norm_num : (1:ℝ)≠0)] at hclosure
  exact fun y hy => hclosure hy

/-- Uniform pointwise gradient bound for a classical cutoff field on the closed
upper side. Only its upper-side amplitude and upper-side Hessian integral occur. -/
theorem upper_derivative_of_upper_hessian_four :
    ∃ C : ℝ≥0, ∀ (a : ℝ) (u : SpatialPoint → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
    ∀ m T : ℝ, (∀ y : SpatialPoint, a < y 0 → |u y| ≤ m) →
      (∫ y in {x : SpatialPoint | a < x 0}, ‖iteratedFDeriv ℝ 2 u y‖^(4:ℕ)) ≤ T →
      ∀ j : SpatialIndex, ∀ x : SpatialPoint, a ≤ x 0 → |partialD j u x| ≤ 4*m+C*(1+T) := by
  obtain ⟨C,hC⟩ := derivative_on_closed_unit_ball
  refine ⟨C,?_⟩
  intro a u hu hc m T hm hT j x hx
  let n := spatialDirection 0
  let p := x+n
  let ψ := fun z => u (p+z)
  let H := {y : SpatialPoint | a < y 0}
  let U := ball (0:SpatialPoint) 1
  let g := fun y => ‖iteratedFDeriv ℝ 2 u y‖^(4:ℕ)
  have hψ : ContDiff ℝ 2 ψ := hu.comp (contDiff_const.add contDiff_id)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addLeft p)
  have hsub : U ⊆ (fun z : SpatialPoint => p+z) ⁻¹' H := by
    intro z hz
    have hn : ‖z‖ < 1 := by simpa only [U,mem_ball,dist_zero_right] using hz
    have h0 : |z 0| ≤ ‖z‖ := PiLp.norm_apply_le z 0
    change a < (p+z) 0
    have hn0 : n 0 = 1 := by simp [n,spatialDirection]
    simp only [p,PiLp.add_apply,hn0]
    linarith only [hx,neg_abs_le (z 0),h0,hn]
  have hs : (∫ z in U, ‖iteratedFDeriv ℝ 2 ψ z‖^(4:ℕ)) ≤ T := by
    simp only [ψ,iteratedFDeriv_comp_add_left]
    change (∫ z in U, g (p+z)) ≤ T
    have hgs : Integrable (fun z : SpatialPoint => g (p+z)) volume := by
      have hc' := (hψ.continuous_iteratedFDeriv (m:=2) le_rfl).memLp_of_hasCompactSupport
        (μ:=volume) (p:=4) (hψc.iteratedFDeriv (𝕜:=ℝ) 2)
      have hh := hc'.integrable_norm_pow (p:=4) (by norm_num)
      simpa only [g,ψ,iteratedFDeriv_comp_add_left] using hh
    have heq := (measurePreserving_add_left volume p).setIntegral_preimage_emb (Homeomorph.addLeft p).measurableEmbedding g H
    apply (integral_mono_measure (Measure.restrict_mono_set (μ:=volume) hsub)
      (ae_of_all _ (fun z : SpatialPoint => (show 0 ≤ g (p+z) by dsimp [g]; positivity))) hgs.integrableOn).trans
    exact heq.le.trans hT
  have hneg : -n ∈ closedBall (0:SpatialPoint) 1 := by simp [n,spatialDirection,mem_closedBall]
  have hh := hC ψ hψ hψc m T (fun y hy => hm _ (hsub hy)) hs j (-n) hneg
  simpa only [ψ,partialD,fderiv_comp_add_left,p,add_neg_cancel_right] using hh

end JSPPenrose.FixedProfileJet
