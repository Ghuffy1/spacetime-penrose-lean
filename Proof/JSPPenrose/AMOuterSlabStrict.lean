import JSPPenrose.AMOuterSlabLimits

/-! A scale-independent strict saddle inequality on every thin clipped disk. -/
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

def Favorable (D : Background) (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ)
    (M ρ : ℝ) (y : SpatialPoint) : Prop :=
  let z := p + ρ • y
  let G := invAt D z
  let H := bent D p d z
  let V := projectedSlope G d y
  0 < -d₂ G H ∧ 4*head d y ^ 3 < -d₂ G H + bil H V V - M * (ρ * length G d y)

theorem eventually_favorable {Y : ℕ → SpatialPoint} {R : ℕ → ℝ} (hD : Normalized D p)
    (he : |d (spatialDirection e)| = 1) (M : ℝ) (hR : Lim R 0)
    (hY : Tendsto Y atTop (𝓝 y)) (hy : d y = 0) :
    ∀ᶠ n in atTop, Favorable D p d M (R n) (Y n) := by
  have hz : Tendsto (fun n => p + R n • Y n) atTop (𝓝 p) := by
    simpa only [zero_smul,add_zero] using (hR.smul hY).const_add p
  have hg := inverse_limit hD hz
  have hh := bent_limit hD hz d
  have hs := slope_limit d hg hY hy
  have ht := (matrix_limit hg hh).neg
  have hb := bil_limit hh hs hs
  have hl := ((hR.mul (length_limit d hg hY)).const_mul M)
  have ha := (ht.add hb).sub hl
  have hq := ((head_limit d hY).pow 3).const_mul 4
  have hf := strict_flat D p he hy
  rw [zero_mul,mul_zero,sub_zero] at ha
  exact (ht.eventually (lt_mem_nhds hf.1)).and (hq.eventually_lt ha hf.2)

theorem strict_slab (hD : Normalized D p) (he : |d (spatialDirection e)| = 1) (M : ℝ) :
    ∃ δ > (0:ℝ), ∀ ρ, 0 < ρ → ρ ≤ δ → ∀ y : SpatialPoint, ‖y‖ ≤ 2 →
      |d y| ≤ δ → Favorable D p d M ρ y := by
  by_contra! H
  let ε : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hε : Lim ε 0 := tendsto_one_div_add_atTop_nhds_zero_nat
  choose R hr hR Y hb hd hfail using fun n =>
    H (ε n) (show 0 < ε n by unfold ε; positivity)
  have hR' : Lim R 0 := squeeze_zero (fun n => (hr n).le) hR hε
  obtain ⟨y,_,φ,hφ,hY⟩ := (isCompact_closedBall (0:SpatialPoint) 2).tendsto_subseq
    (x:=Y) (fun n => by simpa using hb n)
  have hdy : d y = 0 := by
    have h : Tendsto (fun n => d (Y n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa using hd n) hε)
    exact tendsto_nhds_unique (d.continuous.continuousAt.tendsto.comp hY) (h.comp hφ.tendsto_atTop)
  obtain ⟨n,hn⟩ := (eventually_favorable hD he M (hR'.comp hφ.tendsto_atTop) hY hdy).exists
  exact hfail (φ n) hn

end Slab

end Pinning

end JSPPenrose.AMOuter.Curvature
