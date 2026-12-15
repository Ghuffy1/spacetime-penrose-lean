import JSPPenrose.BrayHalfArithmetic
import JSPPenrose.BrayHalfConeCompare

/-! The radial envelope for the endpoint of a discrete conformal flow.
`d` allows for metric distortion on the Euclidean end and `K` for extending
all potentials across a single fixed compact core. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

def weight (a : ℕ → ℝ) {n : ℕ} (i : Fin n) : ℝ := a i - a (i.val + 1)
def adjusted (d K : ℝ) (C : ℕ → ℝ) {n : ℕ} (i : Fin n) : ℝ := K + d*C i

variable {n : ℕ} {E d K : ℝ} {a B C : ℕ → ℝ} {L : Fin n → ℝ≥0} {Q : Fin n → Profile}

namespace DiscreteCharges
variable (h : DiscreteCharges E n a B C)
include h

theorem positive_weight (i : Fin n) : 0 < weight a i := sub_pos.mpr (h.decrease i i.isLt)

theorem nonneg_adjusted (hd : 0 < d) (hk : 0 ≤ K) (i : Fin n) :
    0 ≤ adjusted d K C i := add_nonneg hk (mul_nonneg hd.le (h.nonneg _ i.isLt))

theorem blend_range {D : Fin n → ℝ} (hq : Q ∈ family D L) (x : SpatialPoint) :
    blend (a n) (weight a) Q x ∈ Icc (0:ℝ) 1 := by
  refine ⟨blend_nonneg hq (h.pos n le_rfl).le h.positive_weight x,?_⟩
  have hs : (∑ i : Fin n, weight a i) = 1-a n := by
    rw [← h.start,← Finset.sum_range_sub' a,← Fin.sum_univ_eq_sum_range]
    rfl
  unfold blend
  apply le_trans (b := a n + ∑ i : Fin n, weight a i)
  · apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (h.positive_weight i).le (band_range (hq i) x).2
  · rw [hs]
    linarith

theorem radial (hE : 0 ≤ E) (hd : 0 < d) (hk : 0 ≤ K)
    (hq : Q ∈ family (adjusted d K C) L) {x : SpatialPoint} {r : ℝ} (hr : 0 < r)
    (hb : ∀ i, r * Q i x ≤ adjusted d K C i) :
    Real.sqrt r * blend (a n) (weight a) Q x ≤
      a n * Real.sqrt r + (K + d*E/2)/Real.sqrt r + 2*Real.sqrt (d*E/2) := by
  let D := d*E/2
  let f : ℕ → ℝ := fun i => if hi : i<n then Q ⟨i,hi⟩ x else 0
  have hD : 0 ≤ D := by unfold D; positivity
  have hr' := Real.sqrt_pos.mpr hr
  have ha : ∀ i < n, f i ≤ 1 ∧
      f i ≤ (K+D)/r + (Real.sqrt D / Real.sqrt r)^2/(a i)^2 := by
    intro i hi
    let j : Fin n := ⟨i,hi⟩
    have hf : f i = Q j x := dite_eq_left hi
    rw [hf]
    refine ⟨(band_range (hq j) x).2,?_⟩
    have hm := mul_le_mul_of_nonneg_left (h.coefficient i hi) hd.le
    have hu : r * Q j x ≤ K + D + D / (a i)^2 := by
      calc
        _ ≤ K + d*C i := hb j
        _ ≤ K + d*(E/2 + E/2 / (a i)^2) := add_le_add le_rfl hm
        _ = _ := by unfold D; ring
    calc
      _ ≤ (K + D + D/(a i)^2)/r :=
        (le_div_iff₀ hr).mpr (by rwa [mul_comm])
      _ = _ := by rw [div_pow,Real.sq_sqrt hD,Real.sq_sqrt hr.le]; ring
  have hh := sum_profile h.start h.pos h.decrease (by positivity) (by positivity) ha
  rw [← Fin.sum_univ_eq_sum_range] at hh
  have he (i : Fin n) : f i.val = Q i x := dite_eq_left i.isLt
  simp only [he] at hh
  calc
    _ ≤ Real.sqrt r * (a n + ((K+D)/r + 2*(Real.sqrt D / Real.sqrt r))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hr'.le
    _ = _ := by
      change _ = a n * Real.sqrt r + (K+D)/Real.sqrt r + 2*Real.sqrt D
      have heq : Real.sqrt r * ((K+D)/r) = (K+D)/Real.sqrt r := by
        field_simp
        rw [Real.sq_sqrt hr.le,mul_comm]
      rw [mul_add,mul_add,heq]
      field_simp
      ring

theorem radial_area (hE : 0 ≤ E) (hd : 0 < d) (hk : 0 ≤ K)
    (hq : Q ∈ family (adjusted d K C) L) {R r ε : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : ∀ i x, 0 < ‖x‖ → ‖x‖ < R → ‖x‖ * Q i x ≤ adjusted d K C i)
    (he : a n * Real.sqrt R ≤ ε) (hc : (K+d*E/2)/Real.sqrt r ≤ ε) :
    coordinateSphereIntegral r (fun x => (blend (a n) (weight a) Q x)^4) ≤
      4*Real.pi*(ε+ε+2*Real.sqrt (d*E/2))^4 := by
  apply sphere_scaled hr
  intro x hx
  refine ⟨(h.blend_range hq x).1,?_⟩
  have hf := h.radial hE hd hk hq (x := x) hr (fun i => by
    rw [← hx]
    exact hb i x (hx.trans_gt hr) (hx.trans_lt hrR))
  exact hf.trans (add_le_add (add_le_add
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrR.le) (h.pos n le_rfl).le).trans he) hc) le_rfl)
end DiscreteCharges

end JSPPenrose.BrayHalf

