import JSPPenrose.AMOuterHeightMaximum
import JSPPenrose.AMOuterLayer

/-! An interior capillarity-gradient bound requiring only a regular unforced strip. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable {C β z : ℝ}

open JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter

variable {T : Set M}

private theorem height_transfer {x W Z : ℝ} (hz : 0 < Z) (hC : 1 ≤ C)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (h : m * x ^ 2 * Z ≤ 150*C)
    (hmax : (W ^ 2 - 1) / 2 ≤ x ^ 4 * ((Z ^ 2 - 1) / 2)) :
    m * W ≤ 151*C := by
  have hc := one_pos.trans_le hC
  have h2 := pow_le_pow_left₀ (show 0 ≤ m * x ^ 2 * Z by positivity) h 2
  have h3 : m ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hm.le (hm1.trans hC) _
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h2,h3,mul_le_mul_of_nonneg_left hmax (sq_nonneg m),
    show 0 ≤ m^2 * x^4 by positivity, sq_nonneg C]

theorem height_estimate (hh : Unforced D T u ν m z) (hm : m ≤ 1)
    (hb : ∀ x ∈ T, Bounds D χ C x) (hp : p ∈ T) (hz : |u p - z| ≤ 2) :
    m * D.jangWeight u p ≤ 151*C := by
  let a := u p
  let Y := T ∩ {x | |u x - a| ≤ 1}
  have hpa : p ∈ Y := ⟨hp,by simp [a]⟩
  have hf : Continuous (fun x => |u x - a|) := (hh.smooth.continuous.sub continuous_const).abs
  have hyc : IsCompact Y := hh.compact.inter_right (isClosed_le hf continuous_const)
  have hstrip (y : M) (hy : y ∈ Y) : |u y - z| ≤ 4 := by
    have hh' : |u y - a| ≤ 1 := hy.2
    unfold a at hh'
    linarith [abs_sub_le (u y) (u p) z]
  obtain ⟨x,hx,hmax⟩ := hyc.exists_isMaxOn ⟨p,hpa⟩
    (score_smooth D 0 hh.smooth (heightCut_smooth hh.smooth a)).continuous.continuousOn
  have hx' : |u x - a| ≤ 1 := hx.2
  have hm' : m * heightCut u a x ^ 2 * D.jangWeight u x ≤ 150*C := by
    rcases hx'.eq_or_lt with he|hl
    · have hz' : heightCut u a x = 0 := by
        have he' := congrArg (fun y : ℝ => y ^ 2) he
        unfold heightCut; simp only [sq_abs,one_pow] at he'; rw [he',sub_self]
      rw [hz']
      have := (hb x hx.1).pos
      simp; positivity
    have hpos : 0 < heightCut u a x := by
      unfold heightCut
      nlinarith [abs_nonneg (u x-a),sq_abs (u x-a)]
    have hY : Y ∈ 𝓝 x := by
      filter_upwards [isOpen_interior.mem_nhds (hh.middle x hx.1 (hstrip x hx)),
        hf.continuousAt.eventually (gt_mem_nhds hl)] with y hy h
      exact ⟨interior_subset hy,le_of_lt h⟩
    have B := hb x hx.1
    refine height_at_maximum B hh.smooth (hh.free hx.1) (hmax.isLocalMax hY) hpos
      hx' hh.visc.le (hh.visc3 x hx.1) hh.mass hm
      ((hh.height x hx.1 (hstrip x hx)).trans B.one) ?_
    filter_upwards [hY] with y hy using hh.equation y hy.1 (hstrip y hy)
  refine height_transfer (D.jangWeight_pos u x) (hb p hp).one hh.mass hm hm' ?_
  have hn : score D u (heightCut u a) 0 p ≤ score D u (heightCut u a) 0 x := hmax hpa
  have hone : heightCut u a p = 1 := by simp [heightCut,a]
  simpa only [score, energy_value, hone, one_pow, one_mul, zero_mul, add_zero, weight_sq,
    add_sub_cancel_left] using hn

theorem height_strip (D : SmoothInitialData M) (hT : IsCompact T) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : M → ℝ) (ν m z : ℝ), Unforced D T u ν m z → m ≤ 1 →
      ∀ p ∈ T, |u p - z| ≤ 2 → m * D.jangWeight u p ≤ K := by
  obtain ⟨C,_,hc,hb⟩ := compact_bounds D hT
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) from contMDiff_const) 0
  have := one_pos.trans_le hc
  exact ⟨151*C,by positivity,fun _ _ _ _ hh hm _ hp hz => height_estimate hh hm hb hp hz⟩

end JSPPenrose.AMOuter.Gradient
