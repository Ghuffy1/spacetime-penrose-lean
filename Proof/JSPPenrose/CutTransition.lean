import JSPPenrose.AMOuterMinimum
import JSPPenrose.BrayHalfCoarea

/-! Regular levels of a compact scalar transition enclose the entire boundary. -/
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

structure Admissible (f : X → ℝ) : Prop where
  unit : SmoothUnit f
  compact : HasCompactSupport f
  face : ∀ x ∈ (𝓡∂ 3).boundary X, f =ᶠ[𝓝 x] fun _ => 1

omit [T2Space X]
lemma Admissible.interior (h : Admissible f) (hx : ∂₃ f x ≠ 0) :
    (𝓡∂ 3).IsInteriorPoint x := by
  apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  intro hb
  apply hx
  rw [mvfderiv_eq_of_eventuallyEq (h.face x hb),mvfderiv_const]

lemma Admissible.cut (h : Admissible f) (ht : t ∈ Ioo (0:ℝ) 1)
    (hr : ∀ x, f x = t → ∂₃ f x ≠ 0) :
    ∃ C : SmoothClosedSurface X, C.Encloses ((𝓡∂ 3).boundary X) ∧
      C.carrier = {x | f x = t} := by
  let W := {x | t ≤ f x}
  let g := fun x => f x - t
  have hg : C∞ g := h.unit.1.sub contMDiff_const
  have he : {x | g x = 0} = {x | f x = t} := by ext; simp [g,sub_eq_zero]
  have hw : IsCompact W := by
    apply h.compact.of_isClosed_subset (isClosed_le continuous_const h.unit.1.continuous)
    exact fun x hx => subset_closure (show f x ≠ 0 from (ht.1.trans_le hx).ne')
  have hx : {x | f x = t} ⊆ W := fun _ h => (Eq.symm h).le
  have hc : IsCompact {x | g x = 0} := by
    rw [he]
    exact hw.of_isClosed_subset (isClosed_eq h.unit.1.continuous continuous_const) hx
  have hk : ∀ x, g x = 0 → ∂₃ g x ≠ 0 := by
    intro x ha
    dsimp [g]
    rw [mvfderiv_fun_sub (h.unit.1.mdifferentiable (by simp) _) mdifferentiableAt_const,
      mvfderiv_const,sub_zero]
    exact hr x (sub_eq_zero.mp ha)
  have hi : ∀ x, g x = 0 → (𝓡∂ 3).IsInteriorPoint x :=
    fun x ha => h.interior (hr x (sub_eq_zero.mp ha))
  let C := RegularLevelSurface.smoothSurface g hg hi hk hc
  refine ⟨C,⟨W,hw,?_,he.le.trans hx,?_⟩,he⟩
  · exact fun x hx => ht.2.le.trans_eq (h.face x hx).self_of_nhds.symm
  exact fun x hx => he.ge (Eq.symm (frontier_le_subset_eq continuous_const h.unit.1.continuous hx))

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
