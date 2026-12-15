import JSPPenrose.SecantInverse

/-! Derivative of the constraint on a normalized vector, with the initial vector of unit length. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments.Feasible.Change
variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {z : S} {x : T}
  {F G : ℝ → S → ℝ} {a b : ℝ} {u : S → ℝ}

lemma normalized {H : ℝ → S → ℝ} {r : ℝ} (h : Change F z a)
    (k : Change G z b) (l : Change H z (2*r)) (h1 : H 0 z = 1) :
    Change (fun s y => 2 * (F s y + (Real.sqrt (H s y))⁻¹ * G s y)) z
      (2 * (a + b - r * G 0 z)) := by
  have hh : Real.sqrt (H 0 z) = 1 := by rw [h1,Real.sqrt_one]
  have hl := (l.sqrt (by rw [h1];norm_num)).inv (by rw [hh];norm_num)
  apply ((h.add (hl.mul k)).scale 2).congr
  rw [hh]
  ring

lemma scalar_combo {ι : Type*} [Fintype ι] {B : ι → ℝ → S → ℝ}
    {l : ι → ℝ} {r : ι → S → ℝ} (hr : ∀ i, ContinuousAt (r i) z)
    (h : ∀ i, Change (B i) z (l i)) :
    Change (fun s y => ∑ i, r i y * B i s y) z (∑ i, r i z * l i) := by
  apply sum
  intro i
  exact ((fixed (hr i)).mul (h i)).congr (by ring)

lemma affine (f g : S → ℝ) (hf : ContinuousAt f z) (hg : ContinuousAt g z) :
    Change (fun t y => f y + t * g y) z (g z) :=
  ((fixed hf).add (param.mul (fixed hg))).congr (by ring)

end Robinson.Moments.Feasible.Change

end JSPPenrose.FixedProfileJet.ExhaustionData
