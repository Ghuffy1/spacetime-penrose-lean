import JSPPenrose.AMOuterWallPatch

/-! Cubically scaled noncollapse from the relative variation inequality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

theorem cube_step {c M a b t : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hsmall : 4096*M*c ≤ 1) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 * (t/4)^3 ≤ M * b^3) (hu : b ≤ c*t^3) :
    a ≤ c * (t/2)^3 := by
  apply (sq_le_sq₀ ha (by positivity)).mp
  apply le_of_mul_le_mul_right _ (show 0 < (t/4)^3 by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hu 3) hM.le).trans ?_)
  calc
    _ = (4096*M*c) * ((c * (t/2)^3)^2 * (t/4)^3) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hsmall

theorem density_lower {v : ℝ → ℝ} {c M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hsmall : 4096*M*c ≤ 1) (ht : 0 < t)
    (hm : Monotone v) (hp : 0 < v (t/2))
    (hg : ∀ r s : ℝ, 0 ≤ r → r < s → s ≤ t → v r ^ 2 * (s-r)^3 ≤ M * v s ^ 3) :
    c*t^3 ≤ v t := by
  by_contra! hn
  let a (n : ℕ) := t * (1/2:ℝ)^n
  have hpos (n : ℕ) : 0 < a n := by unfold a; positivity
  have he (n) : a (n+1) = a n / 2 := by unfold a; rw [pow_succ]; ring
  have hu (n) : a n ≤ t :=
    mul_le_of_le_one_right ht.le (pow_le_one₀ (by norm_num) (by norm_num))
  let r := fun n => t/2 + a n / 2
  have hr (n) : t/2 ≤ r n := le_add_of_nonneg_right (half_pos (hpos n)).le
  have hr' (n) : r n ≤ t := by unfold r; linarith [hu n]
  have hl (n) : 0 ≤ v (r n) := hp.le.trans (hm (hr n))
  have hbound (n : ℕ) : v (r n) ≤ c*(a n)^3 := by
    induction n with
    | zero =>
      have hzero : a 0 = t := by simp [a]
      unfold r
      rw [hzero,add_halves]
      exact hn.le
    | succ n ih =>
      have hd : r n - r (n+1) = a n / 4 := by unfold r; rw [he]; ring
      have hlt : r (n+1) < r n := sub_pos.mp (by rw [hd]; exact div_pos (hpos n) (by norm_num))
      have h := hg (r (n+1)) (r n) ((half_pos ht).le.trans (hr _)) hlt (hr' n)
      rw [hd] at h
      rw [he]
      exact cube_step hc hM hsmall (hpos n) (hl _) (hl n) h ih
  have hlim : Tendsto a atTop (𝓝 0) := by
    simpa only [a,mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul t
  have hh := (hlim.pow 3).const_mul c
  rw [zero_pow (by decide : 3 ≠ 0),mul_zero] at hh
  exact hp.not_ge (ge_of_tendsto hh (Eventually.of_forall fun n => (hm (hr n)).trans (hbound n)))

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
