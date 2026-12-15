import JSPPenrose.NormalizeIdentity
import Mathlib.Analysis.Convex.Cone.Extension

/-! Pointwise bounded functions on an arbitrary family of variation tests. No topology on the family is needed for separation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


def Bdd (f : ι → ℝ) := ∃ C : ℝ, ∀ i, |f i| ≤ C

def Positive (f : ι → ℝ) := ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i

lemma constant (c : ℝ) : Bdd (fun _ : ι => c) := ⟨|c|,fun _ => le_rfl⟩

lemma Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd (f + g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun i => (abs_add_le _ _).trans (add_le_add (ha i) (hb i))⟩

lemma Bdd.smul (hf : Bdd f) (c : ℝ) : Bdd (c • f) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨|c| * a,fun i => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)⟩

def space (ι : Type*) : Submodule ℝ (ι → ℝ) where
  carrier := {f | Bdd f}
  zero_mem' := constant 0
  add_mem' := Bdd.add
  smul_mem' c _ h := Bdd.smul h c

def cone (U : Submodule ℝ (ι → ℝ)) : PointedCone ℝ (space ι) where
  carrier := {f | ∃ g ∈ U, ∀ i, g i ≤ (f : ι → ℝ) i}
  zero_mem' := ⟨0,U.zero_mem,fun _ => le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨g,hg,h⟩ ⟨k,hk,t⟩
    exact ⟨g+k,U.add_mem hg hk,fun i => add_le_add (h i) (t i)⟩
  smul_mem' := by
    rintro ⟨c,hc⟩ _ ⟨g,hg,h⟩
    exact ⟨c • g,U.smul_mem c hg,fun i => mul_le_mul_of_nonneg_left (h i) hc⟩

def constants (a : ι) : Submodule ℝ (space ι) where
  carrier := {f | ∀ i, (f : ι → ℝ) i = (f : ι → ℝ) a}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro f g hf hg i
    exact congrArg₂ (·+·) (hf i) (hg i)
  smul_mem' := by
    intro c f hf i
    exact congrArg (c * ·) (hf i)

def eval (a : ι) : space ι →ₗ[ℝ] ℝ where
  toFun f := f.val a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
