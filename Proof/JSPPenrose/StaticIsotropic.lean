import JSPPenrose.StaticDilation

/-! The original static metric and lapse in terms of the isotropic radius. Compact radial slabs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open SmoothInitialData


namespace Static
variable (P : Static M) {m : ℝ}

def recovered (m r : ℝ) : ℝ := (2*r-m)/(2*r+m)

lemma recovered_bounds {r : ℝ} (hm : 0 < m) (hr : m/2 < r) : recovered m r ∈ Ioo (0 : ℝ) 1 := by
  have ht : 0 < 2*r+m := by linarith
  exact ⟨div_pos (by linarith) ht,(div_lt_one ht).mpr (by linarith)⟩

lemma radius_order {r : ℝ} (hm : 0 < m) (hr : m/2 < r) (x : M) :
    (r ≤ P.radius m x ↔ recovered m r ≤ P.L x) ∧
    (P.radius m x ≤ r ↔ P.L x ≤ recovered m r) := by
  have ht : 0 < 2*r+m := by linarith
  have hp := sub_pos.mpr (P.below x)
  simp only [radius,rad,Function.comp_apply,recovered,le_div_iff₀ ht,div_le_iff₀ ht,
    le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> constructor <;> intro h <;> linarith

lemma recover (hm : 0 < m) (x : M) : recovered m (P.radius m x) = P.L x :=
  le_antisymm ((P.radius_order hm (P.half_lt_radius hm x) x).1.mp le_rfl)
    ((P.radius_order hm (P.half_lt_radius hm x) x).2.mp le_rfl)

theorem radius_slab {a b : ℝ} (hm : 0 < m) (ha : m/2 < a) (hb : m/2 < b) :
    IsCompact (P.radius m ⁻¹' Icc a b) := by
  have h₁ := recovered_bounds hm ha
  have h₂ := recovered_bounds hm hb
  have hi : P.radius m ⁻¹' Icc a b =
      P.s ⁻¹' Icc ((recovered m a)^2) ((recovered m b)^2) := by
    ext x
    simp only [mem_preimage,mem_Icc,(P.radius_order hm ha x).1,(P.radius_order hm hb x).2,s]
    rw [sq_le_sq₀ h₁.1.le (P.positive x).le, sq_le_sq₀ (P.positive x).le h₂.1.le]
  rw [hi]
  exact P.slabs _ _ (sq_pos_of_pos h₁.1) (by nlinarith [h₂.1,h₂.2])

lemma isotropic_lapse (hm : 0 < m) (x : M) :
    P.L x = (1-m/(2*P.radius m x))/(1+m/(2*P.radius m x)) := by
  have hr : 0 < P.radius m x := lt_trans (by positivity) (P.half_lt_radius hm x)
  rw [← P.recover hm x]
  unfold recovered
  field_simp

lemma isotropic_metric (hm : 0 < m) (x : M) (v w : SpatialTangent x) :
    P.h.metric.inner x v w = (1 + m/(2*P.radius m x))^4 * P.flat.metric.inner x v w := by
  have hr : 0 < P.radius m x := lt_trans (by positivity) (P.half_lt_radius hm x)
  have he : (1 + m/(2*P.radius m x)) * P.scale x = 1 := by
    unfold scale
    rw [← P.recover hm x]
    unfold recovered
    field_simp
    ring
  rw [P.flat_metric,← mul_assoc, ← mul_pow,he,one_pow,one_mul]

end Static

namespace Ambient
variable {P : Static M} {X : Type*} [TopologicalSpace X] [NoncompactSpace X]
  [SigmaCompactSpace M] {m : ℝ}

theorem calibration (B : Ambient P X ((1/(4*m))^2)) (hm : 0 < m) :
    P.Calibrated m := ⟨hm,B.endpoints,B.gradient (by positivity)⟩

end Ambient
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
