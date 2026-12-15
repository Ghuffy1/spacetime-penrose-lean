import JSPPenrose.BrayHalfChargeDefect
import JSPPenrose.ScaledDecayBounds

/-! Scale-invariant product estimates through order two. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}

variable {Y₀ : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] {H : SpatialPoint → Y₀}

def Scaled (H : SpatialPoint → Y₀) (R A : ℝ) (x : SpatialPoint) : Prop :=
  ∀ n ≤ 2, ‖iteratedFDeriv ℝ n H x‖ ≤ A/R^n

theorem Scaled.value (h : Scaled H R A x) : ‖H x‖ ≤ A := by
  simpa only [norm_iteratedFDeriv_zero,pow_zero,div_one] using h 0 (by decide)

theorem Scaled.first (h : Scaled H R A x) : ‖fderiv ℝ H x‖ ≤ A/R := by
  simpa only [norm_iteratedFDeriv_one,pow_one] using h 1 (by decide)

theorem Scaled.multiply (hR : 0 < R) (hf : ContDiffAt ℝ ∞ f x)
    (hH : ContDiffAt ℝ ∞ H x) (ha : Scaled f R A x) (hb : Scaled H R B x) :
    Scaled (fun y => f y • H y) R (4*A*B) x := by
  have hA := (norm_nonneg _).trans ha.value
  have hB := (norm_nonneg _).trans hb.value
  intro n hn
  have hprod (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n-i) H x‖ ≤ A*B/R^n := by
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine (mul_le_mul (ha i (hi'.trans hn)) (hb (n-i) ((Nat.sub_le n i).trans hn))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [div_mul_div_comm,← pow_add,Nat.add_sub_of_le hi']
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n-i) H x‖ :=
      norm_iteratedFDeriv_smul_le_at (hf.of_le (by simp)) (hH.of_le (by simp))
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (A*B/R^n) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hprod i hi) (Nat.cast_nonneg _)
    _ = (2:ℝ)^n * (A*B/R^n) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n
    _ ≤ (2:ℝ)^2 * (A*B/R^n) := by gcongr; norm_num
    _ = _ := by ring

theorem Scaled.jet (hG : ContDiffAt ℝ ∞ G x) (h : Scaled (fun y => G y - 1) R A x) :
    Jet G R A x := by
  refine ⟨hG,h.value,?_,?_⟩
  · simpa only [fderiv_sub_const] using h.first
  have h2 := h 2 le_rfl
  rw [← norm_iteratedFDeriv_fderiv (n:=1)] at h2 ⊢
  have he : fderiv ℝ (fun y => G y - 1) = fderiv ℝ G :=
    funext fun _ => fderiv_sub_const _
  rwa [he] at h2

def zoom (f : SpatialPoint → ℝ) (R : ℝ) (x : SpatialPoint) := f (R⁻¹ • x)

theorem smooth_zoom (hf : ContDiff ℝ ∞ f) (R : ℝ) : ContDiff ℝ ∞ (zoom f R) :=
  hf.comp (contDiff_id.const_smul _)

theorem scaled_zoom (hf : ContDiff ℝ ∞ f) (T : ℝ) :
    ∃ A > (0:ℝ), ∀ R > (0:ℝ), ∀ x : SpatialPoint, ‖x‖ ≤ R*T → Scaled (zoom f R) R A x := by
  have hk := isCompact_closedBall (0:SpatialPoint) T
  have h (n : ℕ) := hk.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m:=n) (by simp)).continuousOn
  obtain ⟨a,h₀⟩ := h 0
  obtain ⟨b,h₁⟩ := h 1
  obtain ⟨c,h₂⟩ := h 2
  let A := max 1 (max a (max b c))
  have hp : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A,hp,fun R hR x hx n hn => ?_⟩
  have hy : R⁻¹ • x ∈ closedBall (0:SpatialPoint) T := by
    rwa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR]
  have hb : ‖iteratedFDeriv ℝ n f (R⁻¹ • x)‖ ≤ A := by
    interval_cases n
    · exact (h₀ _ hy).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h₁ _ hy).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact (h₂ _ hy).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have he := iteratedFDeriv_affine_rescale f 0 R⁻¹ (inv_pos.mpr hR) n x
  simp only [zero_add] at he
  unfold zoom
  rw [he,norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity),inv_pow,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hb (by positivity)

end JSPPenrose.BrayHalf.Shell
