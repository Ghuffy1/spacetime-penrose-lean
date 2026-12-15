import JSPPenrose.VariationState

/-! Restriction of positive functionals to each component of a disjoint sum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


variable {A B : Type*} {a : A → ℝ} {b : B → ℝ}

def join (a : A → ℝ) (b : B → ℝ) : A ⊕ B → ℝ := Sum.elim a b

lemma Bdd.join (ha : Bdd a) (hb : Bdd b) : Bdd (Separation.join a b) := by
  obtain ⟨C,hC⟩ := ha
  obtain ⟨D,hD⟩ := hb
  exact ⟨max C D,fun i => by
    cases i with
    | inl x => exact (hC x).trans (le_max_left _ _)
    | inr y => exact (hD y).trans (le_max_right _ _)⟩

lemma Positive.join (ha : Positive a) (hb : Positive b) : Positive (Separation.join a b) := by
  obtain ⟨C,hc,hC⟩ := ha
  obtain ⟨D,hd,hD⟩ := hb
  exact ⟨min C D,lt_min hc hd,fun i => by
    cases i with
    | inl x => exact (min_le_left _ _).trans (hC x)
    | inr y => exact (min_le_right _ _).trans (hD y)⟩

namespace State
variable (M : State (A ⊕ B))

def first : State A where
  L :=
    { toFun f := M.L (join f 0)
      map_add' f g := by
        rw [← map_add]
        congr 1
        funext i
        cases i <;> simp [join]
      map_smul' c f := by
        rw [RingHom.id_apply,← map_smul]
        congr 1
        funext i
        cases i <;> simp [join] }
  positive f hf h := M.positive _ (hf.join (constant 0))
    (fun i => by cases i <;> simp [join,h])

def second : State B where
  L :=
    { toFun f := M.L (join 0 f)
      map_add' f g := by
        rw [← map_add]
        congr 1
        funext i
        cases i <;> simp [join]
      map_smul' c f := by
        rw [RingHom.id_apply,← map_smul]
        congr 1
        funext i
        cases i <;> simp [join] }
  positive f hf h := M.positive _ ((constant 0).join hf)
    (fun i => by cases i <;> simp [join,h])

lemma split (a : A → ℝ) (b : B → ℝ) :
    M.L (join a b) = M.first.L a + M.second.L b := by
  change _ = M.L (join a 0) + M.L (join 0 b)
  rw [← map_add]
  congr 1
  funext i
  cases i <;> simp [join]

lemma split_mass : M.mass = M.first.mass + M.second.mass := by
  have h : (fun _ : A ⊕ B => (1:ℝ)) = join (fun _ => 1) (fun _ => 1) := by
    funext i
    cases i <;> rfl
  exact (congrArg M.L h).trans (M.split _ _)

end State
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
