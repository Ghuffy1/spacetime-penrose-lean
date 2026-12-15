import JSPPenrose.AMOuterSlabStrict

/-! The strict trace inequality excludes interior maxima of excess height. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

namespace Slab
open Sheets

variable {G H A : V₂} {X Y Z : V₁} {D : Background}
    {p z y : SpatialPoint} {e : I} {d : SpatialPoint →L[ℝ] ℝ}
    {a b u f χ : Field} {ν M ρ δ s h t k W β : ℝ}

theorem Lower.impossible (hu : Lower D u ν M (p + ρ • y))
    (hρ : 0 < ρ) (hf : Favorable D p d M ρ y)
    (hm : IsLocalMax (fun z => rim p d ρ z * (u z - t)) (p + ρ • y))
    (he : rim p d ρ (p + ρ • y) * (u (p + ρ • y) - t) = ρ^3)
    (hp : 0 < rim p d ρ (p + ρ • y)) : False := by
  obtain ⟨hg,hh⟩ := hu.contact hρ hm he hp
  rw [rim_scale] at hp
  have hr : 0 < head d y := pos_of_mul_pos_right hp (sq_nonneg _)
  rw [ratio_scale _ _ hρ,blade_scale,mul_smul] at hg
  have hx : head d y ^ 2 • grad u (p + ρ • y) = blade d y :=
    smul_right_injective _ hρ.ne' hg
  let z := p + ρ • y
  let G := invAt D z
  let H := bent D p d z
  let X := grad u z
  have hw : ratio p d ρ z * Real.sqrt (Wsq G X) = ρ * length G d y := by
    rw [length_eq hx]
    unfold z
    rw [ratio_scale _ _ hρ,mul_assoc]
  have h₀ : rim p d ρ z ^ 3 / (ρ^3)^2 = head d y ^ 3 := by
    unfold z
    rw [rim_scale]
    field_simp
  change -d₂ (baseOp G X ν) H - M * (ratio p d ρ z * Real.sqrt (Wsq G X)) ≤
    4 * (rim p d ρ z ^ 3 / (ρ^3)^2) at hh
  rw [hw,h₀,projected_trace hx hr hu.pos] at hh
  have hn : 0 ≤ ν := hu.visc
  have hh' : 0 < -d₂ G H := hf.1
  have hv := mul_nonneg (mul_nonneg hn (Real.sqrt_nonneg (Wsq G X))) hh'.le
  exact (not_le_of_gt hf.2) (by linarith only [hh,hv])

theorem Lower.no_contact (hu : Lower D u ν M z)
    (hρ : 0 < ρ) (hδ : ρ ≤ δ) (hz : z ∈ closedBall p (2*ρ)) (hd : |d (z-p)| ≤ δ*ρ)
    (hf : ∀ R, 0 < R → R ≤ δ → ∀ y : SpatialPoint, ‖y‖ ≤ 2 →
      |d y| ≤ δ → Favorable D p d M R y)
    (hm : IsLocalMax (fun x => rim p d ρ x * (u x - t)) z)
    (he : rim p d ρ z * (u z - t) = ρ^3) (hp : 0 < rim p d ρ z) : False := by
  let y := ρ⁻¹ • (z-p)
  have hy : p + ρ • y = z := by
    unfold y
    rw [smul_inv_smul₀ hρ.ne']; abel
  have hb : ‖y‖ ≤ 2 := by
    rw [mem_closedBall,dist_eq_norm] at hz
    unfold y
    rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),
      ← div_eq_inv_mul,div_le_iff₀ hρ]
  have hd' : |d y| ≤ δ := by
    unfold y
    rwa [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hρ),← div_eq_inv_mul,div_le_iff₀ hρ]
  exact Lower.impossible (u:=u) (ν:=ν) (by rwa [hy]) hρ (hf ρ hρ hδ y hb hd')
    (t:=t) (by rwa [hy]) (by rwa [hy]) (by rwa [hy])

end Slab

end Pinning

end JSPPenrose.AMOuter.Curvature
