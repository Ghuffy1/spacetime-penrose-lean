import JSPPenrose.NormalizeDensity
import JSPPenrose.BoostParameters

/-! Decomposition and symmetry of the Euclidean momentum profile. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


local notation "I₃" => SpatialIndex

lemma stress_pair (p b v w : E) :
    ⟪stress p b v,w⟫ = ⟪p,v⟫ * ⟪b,w⟫ + ⟪b,v⟫ * ⟪p,w⟫ - ⟪b,p⟫ * ⟪v,w⟫ := by
  simp only [stress,inner_sub_left,inner_add_left,real_inner_smul_left]

lemma stress_symmetric (p b v w : E) : ⟪stress p b v,w⟫ = ⟪stress p b w,v⟫ := by
  rw [stress_pair,stress_pair,real_inner_comm v w]
  ring

lemma basis_inner (w : E) (i : I₃) : ⟪spatialDirection i,w⟫ = w i := by
  simp [dot_components,spatialDirection]

lemma matrix_pair (p b v w : E) :
    ∑ i, v i * ⟪stress p b (spatialDirection i),w⟫ = ⟪stress p b v,w⟫ := by
  simp only [stress_symmetric p b _ w,real_inner_comm (spatialDirection _),basis_inner]
  rw [real_inner_comm,dot_components]

lemma sym_pair (p b v w : E) :
    ∑ i, (v i * ((1/2:ℝ) * ⟪stress p b (spatialDirection i),w⟫) +
      (1/2:ℝ) * ⟪stress p b (spatialDirection i),v⟫ * w i) = ⟪stress p b v,w⟫ := by
  have h (i : I₃) : v i * ((1/2:ℝ) * ⟪stress p b (spatialDirection i),w⟫) +
      (1/2:ℝ) * ⟪stress p b (spatialDirection i),v⟫ * w i =
      (1/2:ℝ) * (v i * ⟪stress p b (spatialDirection i),w⟫ +
      w i * ⟪stress p b (spatialDirection i),v⟫) := by ring
  simp only [h,← Finset.mul_sum,Finset.sum_add_distrib,matrix_pair]
  rw [stress_symmetric p b w v]
  ring

def row (p : E) (i j : I₃) (z : E) := (1/2:ℝ) * (stress p (Mean.force 1 z) (spatialDirection i)) j

lemma row_smooth (p : E) (i j : I₃) : ContDiff ℝ ∞ (row p i j) := by
  have hb := Mean.force_smooth 1
  have hs : ContDiff ℝ ∞ (fun z => stress p (Mean.force 1 z) (spatialDirection i)) := by
    have hp : ContDiff ℝ ∞ (fun _ : E => p) := contDiff_const
    have hi : ContDiff ℝ ∞ (fun _ : E => spatialDirection i) := contDiff_const
    have hac : ContDiff ℝ ∞ (fun _ : E => ⟪p,spatialDirection i⟫) := contDiff_const
    have hbc : ContDiff ℝ ∞ (fun z => ⟪Mean.force 1 z,spatialDirection i⟫) := hb.inner ℝ hi
    have hpc : ContDiff ℝ ∞ (fun z => ⟪Mean.force 1 z,p⟫) := hb.inner ℝ hp
    exact ((hac.smul hb).add (hbc.smul hp)).sub (hpc.smul hi)
  have he : (fun z => (stress p (Mean.force 1 z) (spatialDirection i)) j) =
      fun z => ⟪spatialDirection j,stress p (Mean.force 1 z) (spatialDirection i)⟫ :=
    funext fun z => (basis_inner _ _).symm
  unfold row
  apply contDiff_const.mul
  rw [he]
  exact contDiff_const.inner ℝ hs

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
