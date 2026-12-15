import JSPPenrose.JetComponents
import JSPPenrose.JetInvariance

/-! Coordinates for finite weak systems with a general smooth coefficient matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


open scoped Instances
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {p : C(K,E)} {Ω : Set E} {R : ι → (E → ℝ) →ₗ[ℝ] ℝ}

variable {e : κ → E} {l : κ → E →L[ℝ] ℝ} {C : ι → κ → ι → E → ℝ}

def matrix (l : κ → E →L[ℝ] ℝ) (C : ι → κ → ι → E → ℝ) (y : E) :
    E →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ∑ i, ∑ k, (l k).smulRight ((component i).smulRight (fun j => C i k j y))

lemma matrix_reg (l : κ → E →L[ℝ] ℝ) (h : ∀ i k j, ContDiff ℝ ∞ (C i k j)) :
    ContDiff ℝ ∞ (matrix l C) := by
  refine ContDiff.sum fun i _ => ContDiff.sum fun k _ => ?_
  exact contDiff_const.smulRight (contDiff_const.smulRight (contDiff_pi.mpr (h i k)))

lemma matrix_apply (y v : E) (z : ι → ℝ) (j : ι) :
    matrix l C y v z j = ∑ i, ∑ k, (l k v) * (z i * C i k j y) := by
  simp [matrix,_root_.sum_apply,Finset.sum_apply,component]

def Equations (e : κ → E) (C : ι → κ → ι → E → ℝ) (Ω : Set E)
    (R : ι → (E → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ i k, ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω →
    R i (fun y => D g y (e k)) = ∑ j, R j (fun y => g y * C i k j y)

lemma assemble_matrix (l : κ → E →L[ℝ] ℝ) (C : ι → κ → ι → E → ℝ)
    (R : ι → (E → ℝ) →ₗ[ℝ] ℝ) (f : E → ι → ℝ) (v : E) :
    assemble R (fun y => matrix l C y v (f y)) =
      ∑ i, ∑ k, l k v * ∑ j, R j (fun y => f y i * C i k j y) := by
  have he (j : ι) : (fun y => matrix l C y v (f y) j) =
      ∑ i, ∑ k, l k v • (fun y => f y i * C i k j y) := by
    funext y
    simp only [matrix_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  unfold assemble
  simp only [he,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
