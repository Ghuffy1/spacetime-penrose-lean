import JSPPenrose.SegmentStress

/-! Locality of the stress. A convex set containing both endpoints contains every nonzero value of the correction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JSPPenrose.RestCorrection.Density
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable (D : Density) (t : ℝ) (y x : E)

theorem interpolate_tip (ht : t ≤ 1/2) :
    t • x + (1-t) • tip t y x = y := by
  rw [tip,smul_add,smul_smul,stretch_prod ht,one_smul]
  module

variable {K : Set E}

def OnPairs (K : Set E) : Prop := ∀ x z, D (x,z) ≠ 0 → x ∈ K ∧ z ∈ K

theorem OnPairs.flip {D : Density} (hd : D.OnPairs K) : D.flip.OnPairs K :=
  fun x z h => (hd z x h).symm

theorem OnPairs.vel {D : Density} (hd : D.OnPairs K) (i : I) : (D.vel i).OnPairs K :=
  fun x z h => hd x z (right_ne_zero_of_mul h)

theorem push_zero (hd : D.OnPairs K) (hk : Convex ℝ K) (ht : t ∈ Icc (0:ℝ) (1/2))
    (hy : y ∉ K) : D.push t y = 0 := by
  have e : D.kernel t y = fun _ => 0 := by
    funext x
    by_contra h
    obtain ⟨hx,hz⟩ := hd x (tip t y x) (right_ne_zero_of_mul h)
    exact hy ((interpolate_tip t y x ht.2) ▸ hk hx hz ht.1
      (show 0 ≤ 1-t by linarith [ht.2]) (by ring))
  simp [push,e]

theorem avg_zero (hd : D.OnPairs K) (hk : Convex ℝ K) (hy : y ∉ K) (w : ℝ → ℝ) :
    D.avg w y = 0 := by
  unfold avg
  have he : EqOn (fun t => w t * D.push t y) (fun _ => 0) (uIcc (0:ℝ) (1/2)) := by
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    simp only [D.push_zero t y hd hk ht hy,mul_zero]
  rw [intervalIntegral.integral_congr he]
  simp

theorem stress_support (hd : D.OnPairs K) (hk : Convex ℝ K) (i j : I) :
    Function.support (D.stress i j) ⊆ K := by
  intro y h
  by_contra hy
  apply h
  rw [stress,avg_zero _ y ((hd.vel i).vel j) hk hy,
    avg_zero _ y ((hd.flip.vel i).vel j) hk hy,add_zero]

end JSPPenrose.RestCorrection.Density
