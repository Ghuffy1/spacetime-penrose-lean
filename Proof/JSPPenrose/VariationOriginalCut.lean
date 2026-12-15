import JSPPenrose.VariationFreeTrace

/-! Signed cut selection followed by concentration for the second obstacle, allowing the exterior to change. -/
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

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    [TopologicalSpace T] [CompactSpace T] {x : X} {t : T}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

attribute [local instance] cutMeasurable cutBorel
variable {F : TraceFamily X T}

namespace Area
variable (B : Area F) {c : ℝ}

variable {Y T₀ : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    [TopologicalSpace T₀] [CompactSpace T₀] {F₀ : TraceFamily Y T₀}
    {t₀ : T₀} {V : T₀ → ℝ}

structure Included (F₀ : TraceFamily Y T₀) (F : TraceFamily X T)
    (V : T₀ → ℝ) (t₀ : T₀) (t : T) where
  original : T → T₀
  larger : ∀ y, y ≠ t → V t₀ < V (original y)
  free : ∀ s y, y ∈ (𝓡∂ 3).interior Y → y ∈ F₀.surface (original s) →
    y ∈ F₀.surface t₀ ∨
      ∃ x ∈ (𝓡∂ 3).interior X, x ∈ F.surface s ∧ F₀.trace (original s) y = F.trace s x

omit [T2Space X] [T2Space Y] [CompactSpace T] [CompactSpace T₀] in
lemma Included.trace (E : Included F₀ F V t₀ t) (ht : FreeZero F₀ t₀)
    {s : T} (hs : FreeZero F s) : FreeZero F₀ (E.original s) := by
  intro y hi hy
  rcases E.free s y hi hy with he|⟨x,hx,hv,ha⟩
  · exact (F₀.shared hi hy he).trans (ht _ hi he)
  exact ha.trans (hs x hx hv)

omit [T2Space Y] [CompactSpace T₀] in
theorem second (E : Included F₀ F V t₀ t) (ht : FreeZero F₀ t₀)
    (hmax : ∀ s, FreeZero F₀ s → V s ≤ V t₀)
    (h : B.SliceTests U c) (hc : 0 < c) (M : Multipliers U)
    {a : A → ℝ} {b : S → ℝ} {k : T → ℝ} {q : ℝ}
    (hk : Continuous k) (hd : Direction U c a b k q) :
    16 * Real.pi * q - c * k t = M.active.L a - M.boundary.L b := by
  have he : M.area.L k = k t := by
    apply M.area.concentrated M.unit hk
    intro y hy
    have hs := E.trace ht (B.good_support h hc M hy)
    exact congrArg k (of_not_not fun hne => (E.larger y hne).not_ge (hmax _ hs))
  rw [← he]
  exact M.identity hd

end Area
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
