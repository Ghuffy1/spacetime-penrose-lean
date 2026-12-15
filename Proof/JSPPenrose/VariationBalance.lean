import JSPPenrose.VariationMultiplier

/-! The signed expansion and support-energy terms of the normalized first-variation identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


variable {A S T : Type*}
variable {U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)}

structure Direction (U : Submodule ℝ (A ⊕ S ⊕ T → ℝ))
    (c : ℝ) (a : A → ℝ) (b : S → ℝ) (h : T → ℝ) (q : ℝ) : Prop where
  bounds : Bdd a
  face : Bdd b
  objective : Bdd h
  test : join a (join (-b) (fun t => c * h t - 16 * Real.pi * q)) ∈ U

namespace Multipliers
variable (M : Multipliers U) {a : A → ℝ} {b : S → ℝ} {h : T → ℝ} {q c : ℝ}

lemma identity (H : Direction U c a b h q) :
    16 * Real.pi * q - c * M.area.L h = M.active.L a - M.boundary.L b := by
  have hk : Bdd (-b) := by simpa using H.face.smul (-1)
  have hh : Bdd (fun t => c * h t - 16 * Real.pi * q) := by
    simpa only [Pi.add_def,Pi.smul_def,smul_eq_mul,sub_eq_add_neg] using
      (H.objective.smul c).add (constant (-(16 * Real.pi * q)))
  have he := M.balance _ _ _ H.test H.bounds hk hh
  change M.active.L a + (M.boundary.L (-b) + M.area.L
    (c • h - fun _ => 16 * Real.pi * q)) = 0 at he
  rw [map_neg,map_sub,map_smul,smul_eq_mul,State.fixed,M.unit,mul_one] at he
  linarith only [he]

lemma flat (H : Direction U c a 0 0 q) :
    M.active.L a = 16 * Real.pi * q := by
  have he := M.identity H
  simpa only [map_zero,mul_zero,sub_zero] using he.symm

lemma compact (H : Direction U c a b h 0) :
    M.active.L a + c * M.area.L h = M.boundary.L b := by
  have he := M.identity H
  linarith only [he]

end Multipliers
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
