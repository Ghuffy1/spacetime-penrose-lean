module

public import JSPPenrose.ExplicitRadialCompression
public import JSPPenrose.AsymptoticLimits

@[expose] public section
noncomputable section
namespace JSPPenrose
open Set Filter Manifold
open scoped Topology ContDiff Manifold

/-- The nonexpansive compressions used on an end can themselves be chosen to
be genuine smooth diffeomorphisms, so that closed cut competitors stay embedded. -/
theorem exists_radial_end_diffeomorph :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1/4 ∧ ∀ R : ℝ, 0 < R →
      ∃ F : SpatialPoint ≃ₘ⟮𝓘(ℝ, SpatialPoint),𝓘(ℝ, SpatialPoint)⟯ SpatialPoint,
        (∀ x, F x = radialCompression β R x) ∧ LipschitzWith 1 F ∧
        (∀ x, ‖x‖ ≤ R → F x = x) ∧
        (∀ x, 2*R ≤ ‖x‖ → F x = (1-β) • x) := by
  obtain ⟨β,hβ,hbu,hradius⟩ := exists_smooth_radial_compression
  refine ⟨β,hβ,hbu,?_⟩
  intro R hR
  obtain ⟨hr,hid,hlin,ha,hd⟩ := hradius R hR
  let ρ := compressionRadius β R
  let a := compressionScale β R
  have haPos (r : ℝ) : 0 < a r := by have := (ha r).1; dsimp [a]; linarith
  have hβ1 : 0 < 1-β := by linarith
  have hρmono : StrictMono ρ := strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by norm_num) (hd t).1
  have hρonto : Function.Surjective ρ := by
    intro y
    let u := min 0 y
    let v := max (2*R) (y/(1-β))
    have hu : u ≤ R := (min_le_left _ _).trans hR.le
    have hv : 2*R ≤ v := le_max_left _ _
    have huv : u ≤ v := by linarith
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc huv hr.continuous.continuousOn
      (show y ∈ Icc (ρ u) (ρ v) by
        rw [show ρ u = u from hid _ hu,show ρ v = (1-β)*v from hlin _ hv]
        have hyv := (div_le_iff₀ hβ1).mp (show y/(1-β) ≤ v from le_max_right _ _)
        exact ⟨min_le_right _ _,by linarith⟩)
    exact ⟨x,hx⟩
  let B := (hρmono.orderIsoOfSurjective ρ hρonto).toHomeomorph
  have hinv : ContDiff ℝ ∞ (B.symm : ℝ → ℝ) :=
    B.contDiff_symm_deriv (f' := deriv ρ)
      (fun t => ne_of_gt ((by norm_num : (0:ℝ)<1/4).trans_le (hd t).1))
      (fun t => (hr.differentiable (by simp) t).hasDerivAt) hr
  let f := radialCompression (E := SpatialPoint) β R
  let g := fun y : SpatialPoint => (a (B.symm ‖y‖))⁻¹ • y
  have hnf (x : SpatialPoint) : ‖f x‖ = B ‖x‖ := by
    change ‖a ‖x‖ • x‖ = ‖x‖ * a ‖x‖
    rw [norm_smul,Real.norm_of_nonneg (haPos _).le,mul_comm]
  have hng (x : SpatialPoint) : ‖g x‖ = B.symm ‖x‖ := by
    change ‖(a (B.symm ‖x‖))⁻¹ • x‖ = _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (haPos _).le)]
    have he : B.symm ‖x‖ * a (B.symm ‖x‖) = ‖x‖ := B.apply_symm_apply _
    rw [← div_eq_inv_mul]
    exact (div_eq_iff (haPos _).ne').mpr he.symm
  have hA : ContDiff ℝ ∞ a := contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const R).sub contDiff_const)))
  have hfix (x : SpatialPoint) (hx : ‖x‖ ≤ R) : f x = x := by
    simp [f,radialCompression,compressionScale,Real.smoothTransition.zero_of_nonpos
      (show ‖x‖/R-1 ≤ 0 by linarith [(div_le_one hR).mpr hx])]
  have hgf (x : SpatialPoint) : g (f x) = x := by
    change (a (B.symm ‖f x‖))⁻¹ • f x = _
    rw [hnf,B.symm_apply_apply]
    change (a ‖x‖)⁻¹ • a ‖x‖ • x = _
    rw [smul_smul,inv_mul_cancel₀ (haPos _).ne',one_smul]
  have hfg (x : SpatialPoint) : f (g x) = x := by
    change a ‖g x‖ • g x = _
    rw [hng]
    change a _ • (a _)⁻¹ • x = _
    rw [smul_smul,mul_inv_cancel₀ (haPos _).ne',one_smul]
  have hs0 {u : SpatialPoint → SpatialPoint} (hc : ∀ x, ‖x‖ ≤ R → u x = x) : ContDiffAt ℝ ∞ u 0 := by
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0:SpatialPoint)‖ < R by simpa using hR)] with y hy
    exact hc y hy.le
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · exact hx ▸ hs0 hfix
    · exact ((hA.contDiffAt.comp x (contDiffAt_norm ℝ hx)).smul contDiffAt_id)
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · apply hx ▸ hs0 _
      intro y hy
      simpa only [hfix y hy] using hgf y
    · exact (((hA.comp hinv).contDiffAt.comp x (contDiffAt_norm ℝ hx)).inv (haPos _).ne').smul contDiffAt_id
  let F : SpatialPoint ≃ₘ⟮𝓘(ℝ, SpatialPoint),𝓘(ℝ, SpatialPoint)⟯ SpatialPoint :=
    { toEquiv := ⟨f,g,hgf,hfg⟩, contMDiff_toFun := contMDiff_iff_contDiff.mpr hf,
      contMDiff_invFun := contMDiff_iff_contDiff.mpr hg }
  refine ⟨F,fun _ => rfl,?_,hfix,?_⟩
  · have hRad : LipschitzWith 1 ρ := by
      apply lipschitzWith_of_nnNorm_deriv_le (hr.differentiable (by simp))
      intro r
      change ‖deriv (compressionRadius β R) r‖ ≤ (1:ℝ)
      rw [Real.norm_of_nonneg (by linarith [(hd r).1])]
      exact (hd r).2.trans (ha r).2
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    exact radial_lift_norm_sub_le (a := a) (fun r => ⟨(haPos r).le,(ha r).2⟩) hRad x y
  · intro x hx
    change compressionScale β R ‖x‖ • x = _
    simp [compressionScale,Real.smoothTransition.one_of_one_le
      (show 1 ≤ ‖x‖/R-1 by linarith [(le_div_iff₀ hR).mpr hx])]
#print axioms exists_radial_end_diffeomorph
end JSPPenrose

