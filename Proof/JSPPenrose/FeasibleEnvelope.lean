import JSPPenrose.FeasibleEnergy
import JSPPenrose.VariationBounds

/-! A right lower area envelope and supporting energy comparison preclude a uniformly positive area objective. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments.Feasible
open SchwarzschildGraph Separation
variable {I : Type*} {m l : ℝ} {h : I → ℝ} {A : ℝ → ℝ}

def Envelope (A : ℝ → ℝ) (h : I → ℝ) : Prop :=
  ∀ a : ℝ, (∀ i, a < h i) → ∀ᶠ s in 𝓝[>] (0:ℝ), A 0 + s * a ≤ A s

lemma area_bound {a b : ℝ} (h : penroseAreaRadius a ≤ b) : a ≤ 16 * Real.pi * b^2 := by
  have hh := (Real.sqrt_le_iff.mp h).2
  rw [div_le_iff₀ (by positivity : 0 < 16 * Real.pi),mul_comm] at hh
  exact hh

theorem no_positive (hm : 0 < m) (he : A 0 = 16 * Real.pi * m^2)
    (hen : Envelope A h) (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), penroseAreaRadius (A s) ≤ m + s*l) :
    ¬ Positive (fun i => 2 * kappa m * h i - 16 * Real.pi * l) := by
  rintro ⟨ε,hε,hp⟩
  let a := 32 * Real.pi * m * l + m*ε
  have ha (i : I) : a < h i := by
    have hh := hp i
    dsimp [kappa] at hh
    field_simp at hh
    dsimp [a]
    linarith only [hh,mul_pos hm hε]
  have ht : Tendsto (fun s => 32 * Real.pi * m * l + 16 * Real.pi * s * l^2)
      (𝓝[>] (0:ℝ)) (𝓝 (32 * Real.pi * m * l)) := by
    simpa using ((show Continuous (fun s : ℝ => 32 * Real.pi * m * l +
      16 * Real.pi * s * l^2) by fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have hle : a ≤ 32 * Real.pi * m * l := by
    apply ge_of_tendsto ht
    filter_upwards [hen a ha,hb,self_mem_nhdsWithin] with s hs ht' hs'
    rw [he] at hs
    apply le_of_mul_le_mul_left _ (show 0 < s from hs')
    linarith only [hs,area_bound ht']
  exact (lt_irrefl _ (hle.trans_lt (lt_add_of_pos_right _ (mul_pos hm hε))))

end Robinson.Moments.Feasible

end JSPPenrose.FixedProfileJet.ExhaustionData
