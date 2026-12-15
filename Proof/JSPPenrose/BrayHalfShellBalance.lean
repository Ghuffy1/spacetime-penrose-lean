import JSPPenrose.BrayHalfShellDecay

/-! Charging two overlapping annuli against a telescoping energy difference. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t h ρ : ℝ}


theorem energy_split (hf : ContDiff ℝ ∞ f) (hab : a ≤ b) (hbc : b ≤ c) :
    energy (band a c) f = energy (band a b) f + energy (band b c) f := by
  have hd : Disjoint (band a b) (band b c) :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy.1
  have hu : band a c = band a b ∪ band b c := by
    ext x
    simp only [band,mem_ofPred,mem_union]
    grind
  rw [hu,energy,energy,energy,setIntegral_union hd (band_meas b c)
    (integrable_energy (band_bdd _ _) hf) (integrable_energy (band_bdd _ _) hf)]

theorem pairEnergy_split (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hab : a ≤ b)
    (hbc : b ≤ c) :
    pairEnergy (band a c) f g = pairEnergy (band a b) f g + pairEnergy (band b c) f g := by
  unfold pairEnergy
  rw [energy_split hf hab hbc,energy_split hg hab hbc]
  ring

theorem pairEnergy_mono (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hb : Bornology.IsBounded V) (hi : U ⊆ V) :
    pairEnergy U f g ≤ pairEnergy V f g :=
  add_le_add (energy_mono hb hf hi) (energy_mono hb hg hi)

def store (h R : ℝ) (f g : SpatialPoint → ℝ) :=
  pairEnergy (band h (R*5)) f g + low R g 0

def balance (C h R : ℝ) (f g : SpatialPoint → ℝ) :=
  2*C * (pairEnergy (band h (R*5)) f g + pairEnergy (band h (R/16*5)) f g) + low R g 0

theorem store_nn (h R : ℝ) (f g : SpatialPoint → ℝ) :
    0 ≤ store h R f g := add_nonneg (pairEnergy_nn _ _ _) (low_nn _ _ _)

theorem balance_nn (hC : 0 < C) (h R : ℝ) (f g : SpatialPoint → ℝ) :
    0 ≤ balance C h R f g :=
  add_nonneg (mul_nonneg (by positivity) (add_nonneg (pairEnergy_nn _ _ _) (pairEnergy_nn _ _ _)))
    (low_nn _ _ _)

theorem balance_le (hC : 0 < C) (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    balance C h R f g ≤ (4*C+1) * store h R f g := by
  have hv := pairEnergy_mono hf hg (band_bdd h (R*5))
    (band_mono (a:=h) le_rfl (by linarith : R/16*5 ≤ R*5))
  unfold balance store
  linarith [mul_le_mul_of_nonneg_left hv hC.le, pairEnergy_nn (band h (R*5)) f g,
    mul_nonneg hC.le (low_nn R g 0)]

theorem low_le_price (R : ℝ) (f g : SpatialPoint → ℝ) (m : ℝ) :
    low (R/16) f m + low (R/16) g 0 ≤ price R f g m := by
  unfold price
  linarith [pairEnergy_nn (buffer R) f g]

theorem balance_drop (hC : 0 < C) (hR : 0 < R) (hh : h ≤ R/8)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : price R f g m ≤ C * pairEnergy (buffer R) f g + low R g 0 / 4) :
    balance C h (R/16) f g + price R f g m ≤ balance C h R f g := by
  have hv := pairEnergy_mono hf hg (band_bdd h (R*(1/8)))
    (band_mono (a:=h) le_rfl (by linarith : R/16/16*5 ≤ R*(1/8)))
  have he := pairEnergy_split hf hg (by linarith : h ≤ R*(1/8)) (by linarith : R*(1/8) ≤ R*5)
  unfold balance
  have hb : pairEnergy (band h (R/16/16*5)) f g + pairEnergy (buffer R) f g ≤
      pairEnergy (band h (R*5)) f g := by
    rw [he]
    exact add_le_add hv le_rfl
  linarith [mul_le_mul_of_nonneg_left hb hC.le,low_le_price R f g m,low_nn (R/16) f m,
    low_nn R g 0]

end JSPPenrose.BrayHalf.Shell
