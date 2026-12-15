import JSPPenrose.BrayHalfAnnularPoincare

/-! A change of scale improves the weighted zeroth order term up to a local energy error. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t h ρ : ℝ}


def side (R : ℝ) := band (R*4) (R*(9/2))
def buffer (R : ℝ) := band (R*(1/8)) (R*5)
def connector (R : ℝ) := band (R*(1/4)) (R*(9/2))

def pairEnergy (U : Set SpatialPoint) (f g : SpatialPoint → ℝ) := energy U f + energy U g
def low (R : ℝ) (f : SpatialPoint → ℝ) (m : ℝ) := osc (side R) f m / R^2

def price (R : ℝ) (f g : SpatialPoint → ℝ) (m : ℝ) :=
  pairEnergy (buffer R) f g + low (R/16) f m + low (R/16) g 0

theorem pairEnergy_nn (U : Set SpatialPoint) (f g : SpatialPoint → ℝ) :
    0 ≤ pairEnergy U f g := add_nonneg (energy_nn _ _) (energy_nn _ _)

theorem low_nn (R : ℝ) (f : SpatialPoint → ℝ) (a : ℝ) :
    0 ≤ low R f a := div_nonneg (osc_nn _ _ _) (sq_nonneg _)

theorem side_pos (hR : 0 < R) : 0 < volume.real (side R) :=
  band_pos (by positivity) (by linarith)

theorem side_bdd (R : ℝ) : Bornology.IsBounded (side R) := band_bdd _ _

theorem side_vol :
    volume.real (side (R/16)) = volume.real (side R) / 4096 := by
  by_cases hR : 0 < R
  · unfold side
    rw [scale_vol (by positivity : 0 < R/16),scale_vol hR]
    ring
  · have hempty (s : ℝ) (hs : s ≤ 0) : side s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨h,j⟩
      linarith
    simp [hempty R (by linarith), hempty (R/16) (by linarith)]

theorem side_le_connector (hR : 0 < R) : side R ⊆ connector R :=
  band_mono (by linarith) le_rfl

theorem ring_le_connector (hR : 0 < R) : side (R/16) ⊆ connector R :=
  band_mono (by linarith) (by linarith)

theorem connector_le_buffer (hR : 0 < R) : connector R ⊆ buffer R :=
  band_mono (by linarith) (by linarith)

theorem inner_osc (hR : 0 < R) (hg : Continuous g) (a m : ℝ) :
    osc (side (R/16)) g a ≤ 3 * osc (connector R) g m + osc (side R) g a / 1024 := by
  have h := means (side_bdd R) hg a m
  have h1 := osc_mono (band_bdd _ _) hg m (side_le_connector hR)
  have h2 := osc_mono (band_bdd _ _) hg m (ring_le_connector hR)
  have h3 := osc_shift (side_bdd (R/16)) hg a m
  rw [side_vol] at h3
  linarith! [osc_nn (connector R) g m]

theorem low_inner (hR : 0 < R) (hg : Continuous g)
    (h : osc (connector R) g m ≤ C * R^2 * energy (buffer R) g) (a : ℝ) :
    low (R/16) g a ≤ 768 * C * energy (buffer R) g + low R g a / 4 := by
  have hi := inner_osc hR hg a m
  unfold low
  field_simp
  linarith!

theorem low_mean (hR : 0 < R) (hf : Continuous f)
    (h : osc (connector R) f m ≤ C * R^2 * energy (buffer R) f) :
    low (R/16) f m ≤ 256 * C * energy (buffer R) f := by
  have hi := osc_mono (band_bdd _ _) hf m (ring_le_connector hR)
  unfold low
  field_simp
  linarith!

theorem decay :
    ∃ C > (0:ℝ), ∀ R > (0:ℝ), ∀ f g : SpatialPoint → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ g → ∃ m,
        price R f g m ≤ C * pairEnergy (buffer R) f g + low R g 0 / 4 := by
  obtain ⟨D,hD,h⟩ := band_poincare (a:=1/8) (b:=1/4) (c:=9/2) (d:=5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1+768*D,by positivity,fun R hR f g hf hg => ?_⟩
  obtain ⟨m,hm⟩ := h R hR f hf
  obtain ⟨n,hn⟩ := h R hR g hg
  have hf' := low_mean hR hf.continuous hm
  have hg' := low_inner hR hg.continuous hn 0
  refine ⟨m,?_⟩
  unfold price pairEnergy
  linarith [mul_nonneg hD.le (energy_nn (buffer R) f)]

end JSPPenrose.BrayHalf.Shell
