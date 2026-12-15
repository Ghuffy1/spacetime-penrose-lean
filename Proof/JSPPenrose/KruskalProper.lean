import JSPPenrose.KruskalMetric

/-! The null product recovers the Killing norm and forces compact preimages. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Kruskal
open SchwarzschildGraph
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000
variable {m l t : ℝ}

def capacity (s : ℝ) := horizonFactor s ^ 2 * s
def product (v : Space) := -v.1.1 * v.1.2

lemma product_cont : Continuous product := by unfold product; fun_prop
lemma capacity_eq {s : ℝ} (hs : s < 1) :
    capacity s = Real.exp (1/(1-s)) * (s/(1-s)) := by
  rw [capacity,factor_square hs]
  ring

theorem capacity_mono : StrictMonoOn capacity (Ico 0 1) := by
  rintro s ⟨h₁,h₂⟩ t ⟨_,h₃⟩ h
  rw [capacity_eq h₂,capacity_eq h₃]
  have h4 := sub_pos.mpr h₂
  have h5 := sub_pos.mpr h₃
  have hp : s/(1-s) < t/(1-t) := (div_lt_div_iff₀ h4 h5).mpr (by nlinarith)
  have he := Real.exp_le_exp.mpr (one_div_le_one_div_of_le h5 (sub_le_sub_left h.le 1))
  exact (mul_le_mul_of_nonneg_right he (div_nonneg h₁ h4.le)).trans_lt
    (mul_lt_mul_of_pos_left hp (Real.exp_pos _))

theorem capacity_le {s R : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hr : 0 ≤ R)
    (he : capacity s ≤ R) : s ≤ R/(1+R) := by
  rw [capacity_eq hs.2] at he
  have h4 := sub_pos.mpr hs.2
  have h5 : (1:ℝ) ≤ Real.exp (1/(1-s)) :=
    Real.one_le_exp_iff.mpr (one_div_pos.mpr h4).le
  have hi := (one_mul (s/(1-s))).symm.le.trans
    ((mul_le_mul_of_nonneg_right h5 (div_nonneg hs.1 h4.le)).trans he)
  have hk := (div_le_iff₀ h4).mp hi
  rw [le_div_iff₀ (by positivity : 0 < 1+R)]
  nlinarith

theorem proper {X : Type*} [TopologicalSpace X] {A : X → Space} {N : X → ℝ}
    (hc : Continuous A) (hr : ∀ x, N x ∈ Ico (0:ℝ) 1)
    (ht : Tendsto N (cocompact X) (𝓝 1)) (he : ∀ x, product (A x) = capacity (N x)) :
    IsProperMap A := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hc,?_⟩
  intro K hk
  obtain ⟨R,hR⟩ := (hk.image product_cont).bddAbove
  let U := max 0 R
  have hu : 0 ≤ U := le_max_left _ _
  have h1 : U/(1+U) < 1 := (div_lt_one (by positivity : 0 < 1+U)).mpr (by linarith)
  obtain ⟨L,hL,hb⟩ := mem_cocompact.mp (ht.eventually_const_lt h1)
  apply hL.of_isClosed_subset (hk.isClosed.preimage hc)
  intro x hx
  by_contra hn
  have hs : capacity (N x) ≤ U :=
    (he x).symm.le.trans ((hR (mem_image_of_mem product hx)).trans (le_max_right _ _))
  exact (hb hn).not_ge (capacity_le (hr x) hu hs)

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
