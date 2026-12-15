import JSPPenrose.AMOuterSeparate

/-! The limiting tangent planes agree, and the finite disks approach on opposite sides. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

variable {E : Set SpatialPoint} {B : ℕ → Set SpatialPoint} {p z : SpatialPoint}
    {A C : Seq} {a b c : Field} {x y : ℕ → SpatialPoint}
    {i j u v : ℕ → ℕ} {e l : I} {r R ρ s α δ : ℝ}
    {d : SpatialPoint →L[ℝ] ℝ}

theorem Plate.limit_sign (h : Plate p B i e r A a)
    (k : Plate p B j l R C c) (hρ : 0 < ρ) (hr : ρ ≤ R)
    (hp : ∀ᶠ m in atTop, ∀ z ∈ closedBall p ρ, 0 ≤ s * a (project l (C m) z)) :
    IsLocalMin (fun z => s * a (project l c z)) p := by
  have he := project_of_zero l k.zero
  have hc : ContinuousAt (project l c) p :=
    continuousAt_id.sub (k.smooth.smooth.continuousAt.smul continuousAt_const)
  filter_upwards [closedBall_mem_nhds p hρ,hc.eventually (show ∀ᶠ z in 𝓝 (project l c p),
    Germ a z from he.symm ▸ h.smooth.near)] with z hz hg
  rw [he,h.zero,mul_zero]
  have h₁ := project_tendsto l (k.limit.tendsto_at (closedBall_subset_closedBall hr hz))
  exact ge_of_tendsto ((tendsto_const_nhds (x:=s)).mul
    (hg.smooth.continuousAt.tendsto.comp h₁)) (hp.mono fun _ hn => hn _ hz)

theorem Plate.tangent (k : Plate p B j l R C c)
    (hd : HasFDerivAt b d p) (hm : IsLocalMin (fun z => b (project l c z)) p) :
    HasFDerivAt (fun z => d (spatialDirection l) * c z) d p := by
  have h₁ := k.smooth.diff.hasFDerivAt
  have h₂ := (hasFDerivAt_id (𝕜:=ℝ) p).sub (h₁.smul_const (spatialDirection l))
  have h₃ : HasFDerivAt b d (project l c p) := by rwa [project_of_zero _ k.zero]
  have he := hm.hasFDerivAt_eq_zero (h₃.comp p h₂)
  have he' : d (spatialDirection l) • fderiv ℝ c p = d := by
    ext v
    have hv := congrArg (fun A : SpatialPoint →L[ℝ] ℝ => A v) he
    simp only [ContinuousLinearMap.comp_apply,_root_.sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,map_sub,map_smul,smul_eq_mul,_root_.zero_apply] at hv
    rw [_root_.smul_apply,smul_eq_mul,mul_comm]
    exact (sub_eq_zero.mp hv).symm
  have hh := h₁.const_mul (d (spatialDirection l))
  rw [he'] at hh
  exact hh

theorem Plate.opposite (k : Plate p B j l R C c)
    (hd : HasFDerivAt b d p) (h₀ : b p = 0) (hα : d (spatialDirection l) ≠ 0)
    (hp : ∀ᶠ m in atTop, 0 ≤ b (project l (C m) p))
    (ho : ∀ᶠ m in atTop, C m p ≠ 0) :
    ∀ᶠ m in atTop, d (spatialDirection l) * C m p < 0 := by
  have hc := project_tendsto l (k.limit.tendsto_at (mem_closedBall_self k.pos.le))
  rw [project_of_zero _ k.zero] at hc
  obtain ⟨D,hD,hz⟩ := near_linear hd h₀ (show 0 < |d (spatialDirection l)|/2 by
    exact half_pos (abs_pos.mpr hα))
  filter_upwards [hp,ho,hc.eventually (closedBall_mem_nhds p hD)] with m hm hn h'
  by_contra! he
  have hw := hz _ h'
  rw [project_displacement,show project l (C m) p - p =
    -(C m p • spatialDirection l) by simp [project],map_neg,map_smul,smul_eq_mul,
    mul_comm (C m p),sub_neg_eq_add,abs_of_nonneg (add_nonneg hm he)] at hw
  have ht := (mul_pos (abs_pos.mpr hα) (abs_pos.mpr hn))
  rw [← abs_mul,abs_of_nonneg he] at ht
  rw [div_mul_eq_mul_div,← abs_mul,abs_of_nonneg he] at hw
  linarith

end Sheets

end JSPPenrose.AMOuter.Curvature
