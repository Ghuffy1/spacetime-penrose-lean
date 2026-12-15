import JSPPenrose.RadialContinuity

/-! A common finite threshold for the logarithmic growth rate follows from positivity and compactness. -/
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


variable {B C t m R ε r : ℝ} {x : E}

variable {p : RadialParameters} {S : Set FirstData}

theorem radial_covector (h : p.1.1.PosDef) (i : I) :
    ContinuousAt (fun w : RadialParameters => radialCovector w.1 w.2.1 i) p := by
  unfold radialCovector
  apply radial_cont_sum
  intro a
  have hv : ContinuousAt (fun w : RadialParameters => ∑ j, w.1.1⁻¹ a j * w.2.1 j) p :=
    radial_cont_sum (f := fun j w => w.1.1⁻¹ a j * w.2.1 j)
      fun j => (radial_inv h a j).mul (radial_n p j)
  exact hv.mul (radial_k p a i)

theorem radial_cost (h : p.1.1.PosDef) :
    ContinuousAt (fun w : RadialParameters => radialCost w.1 w.2.1) p := by
  unfold radialCost
  apply ContinuousAt.sqrt
  apply radial_cont_sum
  intro i
  apply radial_cont_sum
  intro j
  exact ((radial_inv h i j).mul (radial_covector h i)).mul (radial_covector h j)

def growthThreshold (w : RadialParameters) :=
  2 + (1-radialDrift w.1 w.2.1 w.2.2 + radialCost w.1 w.2.1) / radialWeight w.1 w.2.1

theorem growth_continuous (h : p.1.1.PosDef) (hn : ‖p.2.1‖ = 1) (ht : p.2.2 ≠ 0) :
    ContinuousAt growthThreshold p :=
  continuousAt_const.add (((continuousAt_const.sub (radial_drift h ht)).add
    (radial_cost h)).div (radial_weight h) (radialWeight_pos h hn).ne')

def GrowthBound (S : Set FirstData) (B C : ℝ) : Prop :=
  ∀ d ∈ S, ∀ n : E, ‖n‖ = 1 → ∀ t ∈ Icc (1/2:ℝ) B,
    1 ≤ (C-2) * radialWeight d n + (radialDrift d n t - radialCost d n)

set_option maxHeartbeats 760000 in
theorem PositiveFamily.growth (h : PositiveFamily S) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ GrowthBound S B C := by
  let T : Set RadialParameters := S ×ˢ (sphere (0:E) 1 ×ˢ Icc (1/2:ℝ) B)
  have ht : IsCompact T := h.compact.prod ((isCompact_sphere _ _).prod isCompact_Icc)
  have hg : ContinuousOn growthThreshold T := by
    intro p hp
    exact (growth_continuous (h.positive _ hp.1) (by simpa using hp.2.1)
      (ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le hp.2.2.1))).continuousWithinAt
  obtain ⟨K,hK⟩ := (ht.image_of_continuousOn hg).bddAbove
  refine ⟨max K 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun d hd n hn t hu => ?_⟩
  have hm : growthThreshold (d,n,t) ≤ max K 1 := le_trans
    (hK ⟨(d,n,t),⟨hd,by simpa using hn,hu⟩,rfl⟩) (le_max_left _ _)
  change 2 + (1-radialDrift d n t+radialCost d n)/radialWeight d n ≤ _ at hm
  have hi := (div_le_iff₀ (radialWeight_pos (h.positive _ hd) hn)).mp
    (show (1-radialDrift d n t+radialCost d n)/radialWeight d n ≤ max K 1-2 by linarith)
  linarith

end JSPPenrose.RestCorrection
