import JSPPenrose.VariationBounds

/-! Positivity, norm bounds and normalization of scalar multipliers on the bounded test domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


structure State (ι : Type*) where
  L : (ι → ℝ) →ₗ[ℝ] ℝ
  positive : ∀ f, Bdd f → (∀ i, 0 ≤ f i) → 0 ≤ L f

namespace State
variable (M : State ι)
def mass := M.L (fun _ => 1)

lemma nonnegative : 0 ≤ M.mass := M.positive _ (constant 1) fun _ => zero_le_one

lemma fixed (r : ℝ) : M.L (fun _ => r) = r * M.mass := by
  simpa only [mass,Pi.smul_def,smul_eq_mul,mul_one] using M.L.map_smul r (fun _ => 1)

lemma mono (hf : Bdd f) (hg : Bdd g) (h : ∀ i, f i ≤ g i) : M.L f ≤ M.L g := by
  have hm : Bdd (-f) := by simpa using hf.smul (-1)
  have hp : 0 ≤ M.L (g + -f) :=
    M.positive _ (hg.add hm) (fun i => by simpa using sub_nonneg.mpr (h i))
  rw [map_add,map_neg,← sub_eq_add_neg] at hp
  exact sub_nonneg.mp hp

lemma lower (hf : Bdd f) (h : ∀ i, r ≤ f i) : r * M.mass ≤ M.L f :=
  (M.fixed r).symm.trans_le (M.mono (constant r) hf h)

lemma bound (h : ∀ i, |f i| ≤ r) : |M.L f| ≤ r * M.mass := by
  have hf : Bdd f := ⟨r,h⟩
  rw [abs_le,← neg_mul]
  exact ⟨M.lower hf fun i => (abs_le.mp (h i)).1,
    (M.mono hf (constant r) fun i => (abs_le.mp (h i)).2).trans_eq (M.fixed _)⟩

lemma zero (hf : Bdd f) (h : M.mass = 0) : M.L f = 0 := by
  obtain ⟨r,hr⟩ := hf
  simpa [h] using M.bound hr

def scale (r : ℝ) (h : 0 ≤ r) : State ι where
  L := r • M.L
  positive _ hf hn := mul_nonneg h (M.positive _ hf hn)

lemma scaled (r : ℝ) (h : 0 ≤ r) (f : ι → ℝ) :
    (M.scale r h).L f = r * M.L f := rfl

def probability (h : 0 < M.mass) := M.scale M.mass⁻¹ (by positivity)

lemma probability_mass (h : 0 < M.mass) : (M.probability h).mass = 1 :=
  inv_mul_cancel₀ h.ne'

end State
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
