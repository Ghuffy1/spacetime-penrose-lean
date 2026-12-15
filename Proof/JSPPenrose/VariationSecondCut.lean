import JSPPenrose.VariationSelection

/-! Concentration of the second area multiplier on the volume-maximal good obstacle. -/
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

variable {I T₀ I₀ : Type*} [TopologicalSpace T] [CompactSpace T]
  {D : I → T → ℝ} {D₀ : I₀ → T₀ → ℝ} {c : ℝ} {V : T₀ → ℝ}
  {t₀ : T₀} {t : T}

structure Enlargement (D₀ : I₀ → T₀ → ℝ) (D : I → T → ℝ) (V : T₀ → ℝ)
    (t₀ : T₀) (t : T) where
  original : T → T₀
  good : ∀ y ∈ Good D, original y ∈ Good D₀
  larger : ∀ y, y ≠ t → V t₀ < V (original y)

namespace Enlargement
variable (E : Enlargement D₀ D V t₀ t) (hm : Maximal D₀ V t₀)
    (H : Detects U c D) (hc : 0 < c) (M : Multipliers U)
include E hm H hc M

omit [CompactSpace T] in
lemma equal {y : T} (hy : y ∈ M.area.support) : y = t := by
  by_contra h
  exact (E.larger y h).not_ge (hm.2 _ (E.good y (H.good hc M hy)))

theorem concentrates {h : T → ℝ} (hh : Continuous h) : M.area.L h = h t :=
  M.area.concentrated M.unit hh (fun _ hy => congrArg h (E.equal hm H hc M hy))

theorem variation {a : A → ℝ} {b : S → ℝ} {h : T → ℝ} {q : ℝ}
    (hh : Continuous h) (ht : Direction U c a b h q) :
    16 * Real.pi * q - c * h t = M.active.L a - M.boundary.L b := by
  rw [← E.concentrates hm H hc M hh]
  exact M.identity ht

end Enlargement
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
