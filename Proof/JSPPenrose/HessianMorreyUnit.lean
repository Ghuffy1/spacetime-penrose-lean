module
public import HalfspacePointwise
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Set Metric Filter LocalLpFreezing EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ENNReal NNReal Topology ContDiff

/-- Morrey embedding for the actual first derivative on the closed unit ball. -/
theorem derivative_quarter_holder_on_closed_unit :
    ∃ C : ℝ≥0, ∀ (u : SpatialPoint → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
    ∀ T : ℝ, (∫ x in ball (0:SpatialPoint) 1, ‖iteratedFDeriv ℝ 2 u x‖^4) ≤ T →
    ∀ x∈closedBall (0:SpatialPoint) 1, ∀ y∈closedBall (0:SpatialPoint) 1,
      dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ C*(1+T)*dist x y^(1/4:ℝ) := by
  obtain ⟨C,hC⟩ := Embedding.exists_holderOnWith_of_hasWeakFDerivOn (E:=SpatialPoint) (F:=SpatialPoint →L[ℝ] ℝ)
    (μ:=volume) (d:=3) (p:=4) finrank_euclideanSpace_fin (by decide) (by norm_num) 0 (r:=1) (by norm_num)
  refine ⟨C,?_⟩
  intro u hu hc T hT
  let U := ball (0:SpatialPoint) 1
  let μ := (volume : Measure SpatialPoint).restrict U
  let v := fderiv ℝ u
  have hv : ContDiff ℝ 1 v := hu.fderiv_right (m:=1) (by norm_num)
  have hvc : HasCompactSupport v := hc.fderiv (𝕜:=ℝ)
  have hdv := hv.continuous_fderiv one_ne_zero
  have hdm := (hdv.memLp_of_hasCompactSupport (μ:=volume) (p:=ENNReal.ofReal 4) (hvc.fderiv (𝕜:=ℝ))).restrict U
  obtain ⟨rep,hrep,hh⟩ := hC v (fderiv ℝ v)
    (hv.continuous.integrable_of_hasCompactSupport hvc).integrableOn hdm (hasWeakFDerivOn_fderiv hv.contDiffOn)
  have heq := Measure.eqOn_open_of_ae_eq hrep isOpen_ball
    (hh.continuousOn (by norm_num [Embedding.morreyExponent])) hv.continuous.continuousOn
  have hH := hu.continuous_iteratedFDeriv (m:=2) le_rfl
  have hhmem := (hH.memLp_of_hasCompactSupport (μ:=volume) (p:=4) (hc.iteratedFDeriv (𝕜:=ℝ) 2)).restrict U
  have hLP := lpNorm_four_pow (μ:=μ) (f:=iteratedFDeriv ℝ 2 u) hH.aestronglyMeasurable
  have hN : lpNorm (iteratedFDeriv ℝ 2 u) 4 μ ≤ 1+T := by
    have ht0 : 0 ≤ T := (integral_nonneg (fun _ => by positivity)).trans hT
    by_cases h : lpNorm (iteratedFDeriv ℝ 2 u) 4 μ ≤ 1
    · linarith
    · have hpow := pow_le_pow_right₀ (le_of_not_ge h) (show 1 ≤ 4 by decide)
      rw [pow_one,hLP] at hpow
      linarith only [hpow,hT]
  have hL : (eLpNorm (fderiv ℝ v) 4 μ).toReal ≤ 1+T :=
    (ENNReal.toReal_mono hhmem.eLpNorm_ne_top (eLpNorm_mono (p:=4) hdv.aestronglyMeasurable
      (fun y => by change ‖fderiv ℝ (fderiv ℝ u) y‖≤_; rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]))).trans hN
  have hinner (x) (hx : x∈U) (y) (hy : y∈U) :
      dist (v x) (v y) ≤ C*(1+T)*dist x y^(1/4:ℝ) := by
    have h := hh.dist_le hx hy
    rw [heq hx,heq hy] at h
    have hexp : (Embedding.morreyExponent 3 4 : ℝ) = 1/4 := by
      rw [Embedding.coe_morreyExponent (d:=3) (p:=4) (by norm_num) (by decide)]
      norm_num
    norm_num only [ENNReal.ofReal_ofNat,NNReal.coe_mul,ENNReal.coe_toNNReal_eq_toReal,hexp] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL C.coe_nonneg) (Real.rpow_nonneg dist_nonneg _))
  have hcl : closure U=closedBall (0:SpatialPoint) 1 := closure_ball _ (by norm_num)
  let D := (C:ℝ)*(1+T)
  have bnd (x) (hx : x∈U) (y) (hy : y∈closure U) :
      dist (v x) (v y) ≤ D*dist x y^(1/4:ℝ) := by
    apply le_on_closure (hinner x hx) (continuous_const.dist hv.continuous).continuousOn
      (continuous_const.mul ((continuous_const.dist continuous_id).rpow_const (fun _ => Or.inr (by norm_num)))).continuousOn hy
  intro x hx y hy
  rw [←hcl] at hx hy
  exact le_on_closure (fun z hz => bnd z hz y hy) (hv.continuous.dist continuous_const).continuousOn
    (continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ => Or.inr (by norm_num)))).continuousOn hx

/-- A common Morrey constant on all translations whose open unit ball lies in
the physical set. The hypothesis pays only the Hessian energy on that set. -/
theorem derivative_quarter_holder_on_unit_in_set :
    ∃ C : ℝ≥0, ∀ (u : SpatialPoint → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
    ∀ (S : Set SpatialPoint) (T : ℝ), (∫ y in S, ‖iteratedFDeriv ℝ 2 u y‖^4) ≤ T →
    ∀ (p : SpatialPoint), ball p 1⊆S →
    ∀ x∈closedBall p 1, ∀ y∈closedBall p 1,
      dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ C*(1+T)*dist x y^(1/4:ℝ) := by
  obtain ⟨C,hC⟩ := derivative_quarter_holder_on_closed_unit
  refine ⟨C,?_⟩
  intro u hu hc S T hT p hsub x hx y hy
  let ψ := fun z => u (p+z)
  let g := fun z => ‖iteratedFDeriv ℝ 2 u z‖^(4:ℕ)
  have hψ : ContDiff ℝ 2 ψ := hu.comp (contDiff_const.add contDiff_id)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addLeft p)
  have hs : (∫ z in ball (0:SpatialPoint) 1, ‖iteratedFDeriv ℝ 2 ψ z‖^(4:ℕ)) ≤ T := by
    simp only [ψ,iteratedFDeriv_comp_add_left]
    change (∫ z in ball (0:SpatialPoint) 1, g (p+z)) ≤ T
    have hgs : Integrable (fun z : SpatialPoint => g (p+z)) volume := by
      have hc' := (hψ.continuous_iteratedFDeriv (m:=2) le_rfl).memLp_of_hasCompactSupport
        (μ:=volume) (p:=4) (hψc.iteratedFDeriv (𝕜:=ℝ) 2)
      have hh := hc'.integrable_norm_pow (p:=4) (by norm_num)
      simpa only [g,ψ,iteratedFDeriv_comp_add_left] using hh
    have hmono : ball (0:SpatialPoint) 1 ⊆ (fun z => p+z) ⁻¹' S := fun z hz => hsub (by simpa [mem_ball,dist_eq_norm] using hz)
    have heq := (measurePreserving_add_left volume p).setIntegral_preimage_emb (Homeomorph.addLeft p).measurableEmbedding g S
    apply (integral_mono_measure (Measure.restrict_mono_set (μ:=volume) hmono)
      (ae_of_all _ (fun z : SpatialPoint => (show 0 ≤ g (p+z) by dsimp [g]; positivity))) hgs.integrableOn).trans
    exact heq.le.trans hT
  have bnd (a : SpatialPoint) (ha : a∈closedBall p 1) : a-p∈closedBall (0:SpatialPoint) 1 := by simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using ha
  have h := hC ψ hψ hψc T hs (x-p) (bnd x hx) (y-p) (bnd y hy)
  have hpx : p+(x-p)=x := by abel
  have hpy : p+(y-p)=y := by abel
  simpa only [ψ,fderiv_comp_add_left,hpx,hpy,dist_sub_right] using h

end JSPPenrose.FixedProfileJet
