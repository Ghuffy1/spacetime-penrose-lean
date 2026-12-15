import JSPPenrose.PhysicalShellPositive
import JSPPenrose.ComponentwiseDecay

/-! Partial derivatives of a decaying tensor on a dilated annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {R : T → ℝ} {A G H L : Field}

variable {a σ : ℝ}

def powerRate (R : T → ℝ) (a : ℝ) : T → ℝ := fun t => R t ^ (-a)

theorem zoom_decay_bound {C r : ℝ} (hc : 0 ≤ C)
    (hr : 1 ≤ r) (hR : ∀ t, r < R t) (ha : 0 ≤ a)
    (f : E → ℝ) {m : ℕ} (hσ : a + m ≤ σ)
    (hf : ∀ x : E, r < ‖x‖ → |f x| ≤ C * ‖x‖ ^ (-σ)) :
    EstimateOn (powerRate R a) window (fun t z => R t ^ m * f (R t • z)) := by
  refine ⟨C,hc,fun t z => ?_⟩
  have ht : 1 ≤ R t := hr.trans (hR t).le
  have hp : 0 < R t := by linarith
  have hz : R t ≤ ‖R t • z.val‖ := by
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact le_mul_of_one_le_right hp.le z.property.1
  have hσ' : 0 ≤ σ := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  change |R t ^ m * f _| ≤ C * |R t ^ (-a)|
  rw [abs_mul,abs_of_pos (pow_pos hp m),abs_of_pos (Real.rpow_pos_of_pos hp _)]
  calc
    _ ≤ R t ^ m * (C * ‖R t • z.val‖ ^ (-σ)) :=
      mul_le_mul_of_nonneg_left (hf _ ((hR t).trans_le hz)) (by positivity)
    _ ≤ R t ^ m * (C * R t ^ (-σ)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hp hz (neg_nonpos.mpr hσ')) hc) (pow_pos hp m).le
    _ = C * R t ^ ((m:ℝ) + (-σ)) := by
      rw [Real.rpow_add hp,Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hc

theorem zoom_estimates {n : ℕ} (hn : n ≤ 2) (h : Regular A)
    (hd : TensorDecay n σ (toTensor A)) (ha : 0 ≤ a) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ {U : Type} (ρ : U → ℝ), (∀ t, r < ρ t) →
    ∀ k ≤ n, ∀ (axes : Fin k → I) (i j : I) (m : ℕ), a + m ≤ σ + k →
      EstimateOn (powerRate ρ a) window (fun t z => ρ t ^ m *
        coordinatePartial k axes (A i j) (ρ t • z)) := by
  obtain ⟨C,hc,r,_,hf⟩ := (tensorDecay_iff_coordinatePartial hn σ (toTensor A) 0
    (fun _ _ => (h.tensor.of_le (by simp)).contDiffAt)).mp hd
  refine ⟨max 1 r,le_max_left _ _,?_⟩
  intro U ρ hρ k hk axes i j m hm
  apply zoom_decay_bound hc.le (le_max_left _ _) hρ ha _ hm
  exact fun z hz => hf k hk z ((le_max_right _ _).trans_lt hz) axes i j

end JSPPenrose.RestCorrection
