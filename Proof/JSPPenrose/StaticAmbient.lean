import JSPPenrose.StaticValues

/-! Uniform scalar endpoint estimates from compactness at finite distance and the end limit. -/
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

variable {X : Type*} [TopologicalSpace X] {P : Static M} {k : ℝ}

/-- X includes the horizon and any putative interior null set. -/
structure Ambient (P : Static M) (X : Type*) [TopologicalSpace X] (k : ℝ) where
  N : X → ℝ
  Z : X → ℝ
  I : Set X
  j : M → X
  N_cont : Continuous N
  Z_cont : Continuous Z
  nonneg : ∀ x, 0 ≤ N x
  below : ∀ x, N x < 1
  N_limit : Tendsto N (cocompact X) (𝓝 1)
  Z_limit : Tendsto Z (cocompact X) (𝓝 k)
  low : ∀ x, N x = 0 → Z x ≤ k
  interior_zero : ∀ x ∈ I, N x = 0 → Z x = 0
  image : Set.range j = I ∩ {x | 0 < N x}
  near : ∀ᶠ x in cocompact X, x ∈ I
  connected : IsPreconnected I
  pull_s : ∀ x, N (j x) = P.s x
  pull_Z : ∀ x, Z (j x) = P.Z x

namespace Ambient

variable (B : Ambient P X k)

lemma low_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, B.N x ≤ a → B.Z x ≤ k + ε := by
  obtain ⟨K,hK,ho⟩ := mem_cocompact.mp
    (B.N_limit.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1))
  let C := K ∩ B.Z ⁻¹' Ici (k + ε)
  have hC : IsCompact C := hK.inter_right (isClosed_Ici.preimage B.Z_cont)
  have hp : ∀ x ∈ C, 0 < B.N x := by
    intro x hx
    refine (B.nonneg x).lt_of_ne ?_
    intro h
    exact (lt_add_of_pos_right k he).not_ge ((show k + ε ≤ B.Z x from hx.2).trans (B.low x h.symm))
  have hq : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ C, a < B.N x := by
    by_cases hn : C.Nonempty
    · obtain ⟨y,hy,hm⟩ := hC.exists_isMinOn hn B.N_cont.continuousOn
      exact ⟨_,half_pos (hp y hy),fun _ hx => (half_lt_self (hp y hy)).trans_le (hm hx)⟩
    · exact ⟨1,one_pos,fun x hx => False.elim (hn ⟨x,hx⟩)⟩
  obtain ⟨a,ha,hu⟩ := hq
  refine ⟨min (1/2) a,lt_min (by norm_num) ha,fun x hx => ?_⟩
  have hmem : x ∈ K := by
    by_contra hn
    exact (ho hn).not_ge (hx.trans (min_le_left _ _))
  by_contra! hz
  exact (hu x ⟨hmem,hz.le⟩).not_ge (hx.trans (min_le_right _ _))

lemma high_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, 1 - a ≤ B.N x → |B.Z x - k| ≤ ε := by
  obtain ⟨K,hK,ho⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp B.Z_limit ε he)
  have hq : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, B.N x < 1-a := by
    by_cases hn : K.Nonempty
    · obtain ⟨y,hy,hm⟩ := hK.exists_isMaxOn hn B.N_cont.continuousOn
      exact ⟨_, half_pos (sub_pos.mpr (B.below y)), fun x hx =>
        (hm hx).trans_lt (by linarith [B.below y])⟩
    · exact ⟨1,one_pos,fun x hx => False.elim (hn ⟨x,hx⟩)⟩
  obtain ⟨a,ha,hu⟩ := hq
  refine ⟨a,ha,fun x hx => ?_⟩
  have h : x ∉ K := fun h => (hu x h).not_ge hx
  rw [← Real.dist_eq]
  exact (ho h).le

include B in
theorem endpoints : Endpoints P.region k := by
  intro ε he
  obtain ⟨a,ha,hu⟩ := B.low_uniform he
  obtain ⟨b,hb,hv⟩ := B.high_uniform he
  refine ⟨min a b, lt_min ha hb, fun x hx => ?_, fun x hx => ?_⟩
  · change P.Z x ≤ _
    rw [← B.pull_Z]
    exact hu _ ((B.pull_s x).le.trans (hx.trans (min_le_left _ _)))
  · change |P.Z x - k| ≤ _
    rw [← B.pull_Z]
    exact hv _ ((sub_le_sub_left (min_le_right a b) 1).trans (hx.trans (B.pull_s x).ge))

end Ambient
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
