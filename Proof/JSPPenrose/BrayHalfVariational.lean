import JSPPenrose.BrayHalfDirichlet

/-! Area estimates for approximate capacitary minimizers. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfVariationalMeas : MeasurableSpace M := borel M
local instance BrayHalfVariationalBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


structure VariationalPath (D : SmoothInitialData M) (Ω : Set M) (n : ℕ) (a d : ℝ)
    (u v : ℕ → M → ℝ) : Prop where
  start : u 0 = fun _ => 1
  cont : ∀ i ≤ n, Continuous (u i)
  range : ∀ i ≤ n, ∀ x, u i x ∈ Icc a 1
  cut : ∀ i ≤ n, EndCutoff Ω (v i)
  sign : ∀ i ≤ n, Subharmonic D (v i)
  away : ∀ i ≤ n, Away D Ω (u i) (v i)
  increment : ∀ i < n, energy D (fun x => v i x - v (i+1) x) ≤
    2 * (energy D (v (i+1)) - energy D (v i)) + 4 * (n:ℝ)⁻¹
  update : ∀ i < n, ∀ x, u i x = u (i+1) x + d * v i x

namespace VariationalPath

variable {a d ε B : ℝ} {n : ℕ} {u v : ℕ → M → ℝ}
    [SigmaCompactSpace M]
    (h : VariationalPath D Ω n a d u v)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (ho : IsOpen Ω)
    (ha : 0 < a) (hd : 0 ≤ d)
    (hf : Transition Ω f)
    (hB : MissingBound D Ω ((cost D (fun _ => 1) f + 1)/a^4) B)
    (hε : 0 < ε)

include h hi ho ha hd hf hB hε in
theorem one_step (i : ℕ) (hit : i < n) :
    area D Ω (u i) ≤ area D Ω (u (i+1)) + (4*d/a^4) *
      (ε*(2*B+1) + ε⁻¹ * (2 * (energy D (v (i+1)) - energy D (v i)) + 4*(n:ℝ)⁻¹)) := by
  have hv := h.cut i hit.le
  have hw := h.cut (i+1) hit
  have hv' := h.sign i hit.le
  have hw' := h.sign (i+1) hit
  have he := (total_energy hi ho hv hv').1
  have he' := (total_energy hi ho hw hw').1
  refine (step hf hv.toCutoff hw.toCutoff (h.cont _ hit) (h.cont _ hit.le)
    ha hd (fun x => (h.range _ hit x).1) (fun x => (h.range _ hit.le x).2)
    (h.update i hit) hB (h.away _ hit) he' (finite_sub hv.smooth hw.smooth he he') hε).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (h.increment i hit) (by positivity)) _) (by positivity)) _

include h hi ho ha hd hf hB hε in
theorem telescope (i : ℕ) (hit : i ≤ n) :
    area D Ω (u 0) ≤ area D Ω (u i) + (4*d/a^4) *
      ((i:ℝ)*(ε*(2*B+1)) + ε⁻¹ * (2 * (energy D (v i) - energy D (v 0)) + (i:ℝ) * (4*(n:ℝ)⁻¹))) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs := h.one_step hi ho ha hd hf hB hε i hit
    rw [Nat.cast_succ]
    linarith only [hs,ih (Nat.le_of_succ_le hit)]

include h hi ho ha hd hf hB hε in
theorem area_estimate (hn : 0 < n) :
    area D Ω (fun _ => 1) ≤ area D Ω (u n) + (4*d/a^4) *
      ((n:ℝ)*(ε*(2*B+1)) + ε⁻¹ * (2 * charge D (v n) + 4)) := by
  have ht := h.telescope hi ho ha hd hf hB hε n le_rfl
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [h.start,show (n:ℝ)*(4*(n:ℝ)⁻¹) = 4 by field_simp] at ht
  have h₀ : 0 ≤ energy D (v 0) := integral_nonneg fun _ => sq_nonneg _
  have hv := (total_energy hi ho (h.cut n le_rfl) (h.sign n le_rfl)).2
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left ((sub_le_self _ h₀).trans hv) (by norm_num)) _)
      (by positivity)) _) (by positivity)) _)

end VariationalPath
end Diffuse

end JSPPenrose.BrayHalf

