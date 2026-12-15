import JSPPenrose.StaticConstant

/-! The high-lapse limit determines every positive value of the normalized gradient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open SmoothInitialData


namespace Static
variable (P : Static M)

lemma W_eq_zero_of_max {x : M} (hm : IsLocalMax P.L x) : P.W x = 0 := by
  have h' : IsLocalMax P.L (chartRay x (P.V x) 0) := by simpa only [chartRay_zero] using hm
  have hl := h'.comp_continuous (chartRay_continuousAt_zero x (P.V x) (P.inside x))
  exact (P.L_self x).symm.trans (hl.hasDerivAt_eq_zero
    (chartRay_comp_hasDerivAt x (P.V x) (P.inside x) ((P.regular x).mdifferentiableAt (by simp))))

variable [SigmaCompactSpace M] {k : ℝ}

theorem high_levels (hk : Endpoints P.region k) (x : M) (hx : P.Z x ≠ 0)
    {b : ℝ} (hb : b < 1) : ∃ y, P.Z y = P.Z x ∧ b < P.s y := by
  by_contra! hc
  let C : Set M := P.Z ⁻¹' {P.Z x}
  have ho : IsOpen C := P.Z_open hk _
  have hi : IsClosed C := isClosed_singleton.preimage P.Z_smooth.continuous
  let S : Set M := P.s ⁻¹' Icc (P.s x) b ∩ C
  have hK : IsCompact S := (P.slabs _ _ (P.bounds x).1 hb).inter_right hi
  have hX : x ∈ S := ⟨⟨le_rfl, hc x rfl⟩, rfl⟩
  obtain ⟨y,hy,hm⟩ := hK.exists_isMaxOn ⟨x,hX⟩ P.regular.continuous.continuousOn
  have hmax : IsLocalMax P.L y := by
    filter_upwards [ho.mem_nhds hy.2] with z hz
    change P.L z ≤ P.L y
    by_cases h : P.s x ≤ P.s z
    · exact hm (show z ∈ S from ⟨⟨h,hc z hz⟩, hz⟩)
    · exact (show P.L z ≤ P.L x by
        unfold s at h
        nlinarith [P.positive x, P.positive z]).trans (hm hX)
  have he : P.Z y = P.Z x := hy.2
  exact hx (he.symm.trans (by rw [Z,P.W_eq_zero_of_max hmax, zero_div]))

theorem value_of_ne_zero (hk : Endpoints P.region k) {x : M} (hx : P.Z x ≠ 0) : P.Z x = k := by
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨a,ha,_,hb⟩ := hk _ (half_pos hp)
  obtain ⟨y,hy,hu⟩ := P.high_levels hk x hx (b := 1-a) (by linarith)
  have h : |P.Z y - k| ≤ |P.Z x - k| / 2 := hb y hu.le
  rw [hy] at h
  exact (half_lt_self hp).not_ge h

lemma Z_values (hk : Endpoints P.region k) (x : M) : P.Z x = 0 ∨ P.Z x = k :=
  or_iff_not_imp_left.mpr (P.value_of_ne_zero hk)

theorem normalized [PreconnectedSpace M] (hk : Endpoints P.region k)
    {x : M} (hx : P.Z x ≠ 0) (y : M) : P.Z y = k := by
  have ht : IsClopen (P.Z ⁻¹' {k}) :=
    ⟨isClosed_singleton.preimage P.Z_smooth.continuous, P.Z_open hk _⟩
  have he := ht.eq_univ ⟨x,P.value_of_ne_zero hk hx⟩
  exact show y ∈ P.Z ⁻¹' {k} by rw [he]; exact mem_univ _

end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
