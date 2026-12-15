import JSPPenrose.VariationSecondCut
import Mathlib.Geometry.Manifold.BumpFunction

/-! A common tangent trace gives a single compactly supported normal displacement of one sign for every cut meeting a small neighborhood. -/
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

structure TraceFamily (X T : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [TopologicalSpace T] where
  surface : T → Set X
  trace : T → X → ℝ
  incidence : IsClosed {p : X × T | p.1 ∈ surface p.2}
  shared : ∀ {x : X} {t s : T}, x ∈ (𝓡∂ 3).interior X → x ∈ surface t →
    x ∈ surface s → trace t x = trace s x
  regular : ContinuousOn (fun p : X × T => trace p.2 p.1)
    {p | p.1 ∈ (𝓡∂ 3).interior X ∧ p.1 ∈ surface p.2}

namespace TraceFamily
variable (F : TraceFamily X T)

def bad (r : ℝ) := {p : X × T | p.1 ∈ F.surface p.2 ∧
    ¬ (p.1 ∈ (𝓡∂ 3).interior X ∧ 0 < r * F.trace p.2 p.1)}

omit [T2Space X] [CompactSpace T] in
lemma bad_closed (r : ℝ) : IsClosed (F.bad r) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro p hp
  by_cases hs : p.1 ∈ F.surface p.2
  · obtain ⟨hi,hr⟩ := of_not_not fun h => hp ⟨hs,h⟩
    have h₁ : ∀ᶠ q : X × T in 𝓝 p, q.1 ∈ (𝓡∂ 3).interior X :=
      continuousAt_fst.eventually (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hi)
    have h₂ := ((F.regular p ⟨hi,hs⟩).const_mul r).eventually (lt_mem_nhds hr)
    rw [eventually_nhdsWithin_iff] at h₂
    filter_upwards [h₁,h₂] with q hq ha
    exact fun h => h.2 ⟨hq,ha ⟨hq,h.1⟩⟩
  filter_upwards [F.incidence.isOpen_compl.mem_nhds hs] with q hq
  exact fun h => hq h.1

omit [T2Space X] in
lemma shared_sign (hi : x ∈ (𝓡∂ 3).interior X) (ht : x ∈ F.surface t) (hn : F.trace t x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ 3).interior X ∧ ∀ s, y ∈ F.surface s → 0 < F.trace t x * F.trace s y := by
  let K := Prod.fst '' F.bad (F.trace t x)
  have hK : IsClosed K := isClosedMap_fst_of_compactSpace _ (F.bad_closed _)
  have hx : x ∉ K := by
    rintro ⟨⟨y,s⟩,⟨hy,h⟩,rfl⟩
    exact h ⟨hi,by rw [F.shared hi hy ht];exact mul_self_pos.mpr hn⟩
  filter_upwards [hK.isOpen_compl.mem_nhds hx,
    ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hi] with y hy ho
  exact ⟨ho,fun s hs => of_not_not fun h => hy ⟨(y,s),⟨hs,fun u => h u.2⟩,rfl⟩⟩

end TraceFamily
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
