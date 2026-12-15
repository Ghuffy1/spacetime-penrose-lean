import JSPPenrose.EndJetBarrier

/-! Control along every Euclidean ray pointing away from a large coordinate ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


def scale (r : ℝ) := r * Real.sqrt r

def size (F : E → P) (x : E) := ‖F x‖ / ‖x‖ + ‖D F x‖

structure Window (F : E → P) (r ε : ℝ) : Prop where
  radius : 1 ≤ r
  small : 0 < ε
  regular : ∀ z, r ≤ ‖z‖ → ContDiffAt ℝ 2 F z
  future : ∀ z, r ≤ ‖z‖ → ‖F z‖ ≤ 2 * (F z).1
  hessian : ∀ z, r ≤ ‖z‖ → ‖D (D F) z‖ ≤ ε * size F z / scale ‖z‖

structure Ray (x v : E) : Prop where
  unit : ‖v‖ = 1
  outward : 0 ≤ ⟪x,v⟫

lemma size_nonneg (F : E → P) (x : E) : 0 ≤ size F x :=
  add_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

lemma scale_pos (hr : 0 < r) : 0 < scale r :=
  mul_pos hr (Real.sqrt_pos.mpr hr)

lemma along {f : E → G} (hf : DifferentiableAt ℝ f (x + s • v)) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (D f (x+s • v) v) s := by
  have h : HasDerivAt (fun t : ℝ => x+t • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt s h

namespace Ray
variable (L : Ray x v)
include L

lemma lower (hs : 0 ≤ s) :
    max ‖x‖ s ≤ ‖x + s • v‖ := by
  have he := norm_add_sq_real x (s • v)
  rw [norm_smul,L.unit,Real.norm_of_nonneg hs,mul_one,real_inner_smul_right] at he
  have h := mul_nonneg hs L.outward
  exact max_le (le_of_sq_le_sq (by nlinarith) (norm_nonneg _))
    (le_of_sq_le_sq (by nlinarith) (norm_nonneg _))

lemma beyond (hs : 0 ≤ s) : ‖x‖ ≤ ‖x + s • v‖ :=
  le_trans (le_max_left _ _) (L.lower hs)

lemma scale_lower (hs : 0 ≤ s) : scale (‖x‖+s) ≤ 4 * scale ‖x + s • v‖ := by
  have h := L.lower hs
  have ha : ‖x‖ + s ≤ 2 * ‖x + s • v‖ := by
    linarith [le_trans (le_max_left _ _) h,le_trans (le_max_right _ _) h]
  have hb : Real.sqrt (‖x‖+s) ≤ 2 * Real.sqrt ‖x + s • v‖ := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
    linarith [norm_nonneg (x+s • v)]
  unfold scale
  exact (mul_le_mul ha hb (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

lemma controlled {f : E → G} (hx : 0 < ‖x‖) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ f (x+s • v))
    (hg : ∀ s ∈ Icc 0 t, ‖D f (x+s • v)‖ ≤ C / scale ‖x+s • v‖) :
    ‖f (x+t • v) - f x‖ ≤ 8 * C / Real.sqrt ‖x‖ := by
  have h := barrier (f := fun s => f (x+s • v)) hx ht
    (show 0 ≤ 4*C by positivity) (fun s hs => along (hf s hs)) (by
      intro s hs
      apply le_trans ((D f (x+s • v)).le_opNorm v)
      rw [L.unit,mul_one]
      apply (hg s hs).trans
      change _ ≤ 4*C / scale (‖x‖+s)
      rw [div_le_div_iff₀ (scale_pos (hx.trans_le (L.beyond hs.1)))
        (scale_pos (add_pos_of_pos_of_nonneg hx hs.1))]
      exact (mul_le_mul_of_nonneg_left (L.scale_lower hs.1) hC).trans_eq (by ring))
  simpa only [zero_smul,add_zero,show 2*(4*C) = 8*C by ring] using h

end Ray
end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
