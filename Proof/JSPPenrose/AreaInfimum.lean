import JSPPenrose.AreaUniform
import JSPPenrose.FeasibleEnvelope

/-! A uniform lower estimate for the area infimum from almost minimizing competitors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments.Velocity.AreaChange
open Feasible
variable {x : Coeff} {s ε M : ℝ}

variable {C I : Type*} [TopologicalSpace I] [CompactSpace I] [Nonempty I]
    {S : Set C} {f : ℝ → C → ℝ} {l : C → ℝ} {h : I → ℝ}

/-- Numerical passage from the uniform area expansion on smooth competitors to
the lower right derivative of the infimum. -/
lemma reduce (hs : S.Nonempty) (hp : ∀ c ∈ S, 0 ≤ f 0 c)
    (hc : Continuous h)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ c ∈ S, f 0 c + s * (l c - ε * f 0 c) ≤ f s c)
    (hb : ∃ K, ∀ c ∈ S, -(K * f 0 c) ≤ l c)
    (ha : ∀ r, (∀ i, r < h i) → ∃ δ > 0,
      ∀ c ∈ S, f 0 c ≤ JSPPenrose.minimumEnclosingArea S (f 0) + δ → r ≤ l c) :
    Envelope (fun s => JSPPenrose.minimumEnclosingArea S (f s)) h := by
  intro a h₀
  let m := JSPPenrose.minimumEnclosingArea S (f 0)
  obtain ⟨i,_,hi⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hv : Continuous (fun ε : ℝ => a + ε * m) := by fun_prop
  have he := hv.continuousAt.eventually_lt_const
    (show a + (0:ℝ) * m < h i by simpa using h₀ i)
  obtain ⟨ε,hε,he'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨δ,hδ,hc⟩ := ha _ (fun j => he'.trans_le (hi (mem_univ j)))
  obtain ⟨K,hK⟩ := hb
  have h₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < 1 - s*ε ∧ 0 < 1 - s*(K+ε) ∧
      m + s*a < (1 - s*(K+ε)) * (m+δ) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have ho : IsOpen {s : ℝ | 0 < 1 - s*ε ∧ 0 < 1 - s*(K+ε) ∧
        m + s*a < (1 - s*(K+ε)) * (m+δ)} := by
      have hA : Continuous (fun s : ℝ => 1 - s*ε) := by fun_prop
      have hB : Continuous (fun s : ℝ => 1 - s*(K+ε)) := by fun_prop
      have hC : Continuous (fun s : ℝ => m + s*a) := by fun_prop
      exact (isOpen_lt (continuous_const (y:=(0:ℝ))) hA).inter
        ((isOpen_lt (continuous_const (y:=(0:ℝ))) hB).inter (isOpen_lt hC (hB.mul_const (m+δ))))
    exact ho.mem_nhds (by simp [hδ])
  filter_upwards [ht ε hε,h₁,self_mem_nhdsWithin] with s ht' hg hs'
  apply le_csInf (hs.image (f s))
  rintro _ ⟨c,hc',rfl⟩
  apply le_trans _ (ht' c hc')
  have hs₀ : 0 < s := hs'
  change m + s*a ≤ _
  rcases le_total (f 0 c) (m+δ) with h|h
  · have hm : m ≤ f 0 c := minimumEnclosingArea_le_cut hp hc'
    linarith only [mul_le_mul_of_nonneg_left hm hg.1.le,
      mul_le_mul_of_nonneg_left (hc c hc' h) hs₀.le]
  linarith only [hg.2.2,mul_le_mul_of_nonneg_left h hg.2.1.le,
    mul_le_mul_of_nonneg_left (hK c hc') hs₀.le]

end Robinson.Moments.Velocity.AreaChange

end JSPPenrose.FixedProfileJet.ExhaustionData
