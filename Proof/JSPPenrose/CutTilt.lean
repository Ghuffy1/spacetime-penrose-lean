import JSPPenrose.CutTests

/-! Bounding the change of a quadratic evaluation by a freely chosen error and the deficit of the inner product. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

variable {z z' : SpatialTangent x}

omit [T2Space X] in
lemma Controls.scale (h : Controls d A M) (x : X) (z : SpatialTangent x) :
    |d.metric.inner x (A x z) z| ≤ M * d.metric.inner x z z := by
  by_cases hz : z = 0
  · simp [hz]
  let c := d.tangentNorm x z
  have hc : 0 < c := lt_of_le_of_ne (d.tangentNorm_nonneg _ _)
    (Ne.symm (mt (d.tangentNorm_eq_zero_iff x z).mp hz))
  have he : c ^ 2 = d.metric.inner x z z := d.tangentNorm_sq _ _
  have hu : d.metric.inner x (c⁻¹ • z) (c⁻¹ • z) = 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul,← he]
    field_simp
  have hb := h x _ hu
  simp only [map_smul,smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hc)] at hb
  rw [← he]
  field_simp at hb
  nlinarith only [hb]

omit [T2Space X] in
theorem Controls.tilt (h : Controls d A M) (hm : 0 ≤ M) (ha : 0 < a)
    (hz : d.metric.inner x z z = 1) (hz' : d.metric.inner x z' z' = 1) :
    |d.metric.inner x (A x z) z - d.metric.inner x (A x z') z'| ≤
      2 * M * a + M / a * (1 - d.metric.inner x z z') := by
  let G := d.metric.inner x
  let u := a • (z + z')
  let v := z - z'
  have he : G (A x (u + v)) (u + v) - G (A x (u - v)) (u - v) =
      4 * a * (G (A x z) z - G (A x z') z') := by
    simp only [u,v,map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
    ring
  have hp : G (u+v) (u+v) + G (u-v) (u-v) =
      2*a^2*G (z+z') (z+z') + 4*(1-G z z') := by
    simp only [u,v,G,map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul,
      hz,hz',d.metric.symm x z' z]
    ring
  have hb : G (z+z') (z+z') ≤ 4 := by
    have hn : 0 ≤ G (z-z') (z-z') := (sq_nonneg _).trans_eq (d.tangentNorm_sq _ _)
    simp only [G,map_add,map_sub,add_apply,sub_apply,hz,hz'] at hn ⊢
    linarith
  have hc := (abs_sub _ _).trans (add_le_add (h.scale x (u+v)) (h.scale x (u-v)))
  change |G (A x (u + v)) (u + v) - G (A x (u - v)) (u - v)| ≤
    M * G (u+v) (u+v) + M * G (u-v) (u-v) at hc
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 4*a),← mul_add,hp] at hc
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*a)
  refine hc.trans ?_
  have hl := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*M*a^2 by positivity)
  change _ ≤ 4*a * (2*M*a + M/a*(1-G z z'))
  rw [mul_add (4*a),← mul_assoc (4*a) (M/a),show 4*a*(M/a)=4*M by field_simp]
  linarith only [hl]

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
