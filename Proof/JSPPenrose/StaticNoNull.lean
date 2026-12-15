import JSPPenrose.StaticAmbient

/-! No interior null set under the continuous extension bounds for the normalized squared gradient. -/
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

namespace Ambient
variable [SigmaCompactSpace M] (B : Ambient P X k)

lemma values {x : X} (hx : x ∈ B.I) : B.Z x = 0 ∨ B.Z x = k := by
  rcases (B.nonneg x).eq_or_lt with h|h
  · exact Or.inl (B.interior_zero x hx h.symm)
  have hj : x ∈ Set.range B.j := by rw [B.image]; exact ⟨hx,h⟩
  obtain ⟨y,rfl⟩ := hj
  rw [B.pull_Z]
  exact P.Z_values B.endpoints y

variable [NoncompactSpace X]

lemma normalized (hk : 0 < k) {x : X} (hx : x ∈ B.I) : B.Z x = k := by
  rcases B.values hx with h|h
  · have hn : cocompact X ≤ 𝓟 B.I := le_principal_iff.mpr B.near
    obtain ⟨y,hy,he⟩ := B.connected.intermediate_value_Ico hx hn B.Z_cont.continuousOn B.Z_limit
      (show k/2 ∈ Ico (B.Z x) k from ⟨h.trans_le (half_pos hk).le, half_lt_self hk⟩)
    rcases B.values hy with hz|hz <;> linarith
  · exact h

theorem no_null (hk : 0 < k) {x : X} (hx : x ∈ B.I) : 0 < B.N x := by
  refine (B.nonneg x).lt_of_ne fun h => ?_
  exact hk.ne ((B.interior_zero x hx h.symm).symm.trans (B.normalized hk hx))

theorem whole_interior (hk : 0 < k) : Set.range B.j = B.I := by
  rw [B.image]
  exact inter_eq_left.mpr fun _ h => B.no_null hk h

include B in
theorem gradient (hk : 0 < k) (x : M) : P.W x = k * P.d x ^ 4 := by
  have h : B.j x ∈ B.I := B.whole_interior hk ▸ Set.mem_range_self x
  have he : P.Z x = k := (B.pull_Z x).symm.trans (B.normalized hk h)
  exact (div_eq_iff (pow_ne_zero 4 (P.d_pos x).ne')).mp he

include B in
theorem positive_gradient (hk : 0 < k) (x : M) : 0 < P.W x := by
  rw [B.gradient hk]
  exact mul_pos hk (pow_pos (P.d_pos x) _)

end Ambient
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
