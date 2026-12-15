import JSPPenrose.AMOuterMinLimits

/-! Intrinsic trace on the free part of the interface, extended by zero elsewhere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

def fullSurface (D : SmoothInitialData M) (E : Set M) : Set M :=
  surface D E ∪ (𝓡∂ 3).boundary M

def freeTrace (D : SmoothInitialData M) (E : Set M) (p : M) : ℝ := by
  classical
  exact if h : (𝓡∂ 3).IsInteriorPoint p ∧ ∃ f, RegularInterface D E p f then
    D.levelTensorTrace h.2.choose p else 0

theorem fullSurface_iff (hp : (𝓡∂ 3).IsInteriorPoint p) :
    p ∈ fullSurface D E ↔ p ∈ surface D E := by
  rw [fullSurface,← (𝓡∂ 3).compl_interior,mem_union,mem_compl_iff]
  exact or_iff_left (not_not.mpr hp)

theorem freeTrace_at (hp : (𝓡∂ 3).IsInteriorPoint p) (h : RegularInterface D E p f) :
    freeTrace D E p = D.levelTensorTrace f p := by
  have ha : (𝓡∂ 3).IsInteriorPoint p ∧ ∃ g, RegularInterface D E p g := ⟨hp,f,h⟩
  rw [freeTrace,dif_pos ha]
  exact (ha.2.choose_spec.nested hp h Subset.rfl).trace D

theorem freeTrace_off (h : p ∉ (𝓡∂ 3).interior M ∩ surface D E) :
    freeTrace D E p = 0 := by
  rw [freeTrace,dif_neg]
  rintro ⟨hp,f,hf⟩
  exact h ⟨hp,hf.mem⟩

variable [SigmaCompactSpace M]

theorem Optimal.freeTrace_ae (he : Optimal D E)
    (hi : (𝓡∂ 3).IsInteriorPoint p) (hp : p ∈ fullSurface D E)
    (hf : C∞ f) (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (hz : f p = 0)
    (hU : S ∈ 𝓝 p) (ho : IsOpen S) (ha : ∀ᵐ z ∂D.volume.restrict S, z ∈ E ↔ f z ≤ 0) :
    freeTrace D E p = D.levelTensorTrace f p := by
  obtain ⟨g,hg⟩ := he.interface hi ((fullSurface_iff hi).mp hp)
  rw [freeTrace_at hi hg]
  exact (hg.plane_of_ae hi hf hr hz hU ho (ha.mono fun _ h => h.mp)).trace D

theorem shared_trace (hi : (𝓡∂ 3).IsInteriorPoint p)
    (he : Optimal D E) (ht : Optimal D T) (hit : Optimal D (E ∩ T))
    (ha : p ∈ fullSurface D E) (hb : p ∈ fullSurface D T) :
    freeTrace D E p = freeTrace D T p := by
  obtain ⟨g,hg⟩ := he.interface hi ((fullSurface_iff hi).mp ha)
  obtain ⟨f,hf⟩ := ht.interface hi ((fullSurface_iff hi).mp hb)
  rw [freeTrace_at hi hg,freeTrace_at hi hf]
  exact hg.common_trace hi hf hit

theorem BinaryLimit.closed {Λ : ℕ → Set M} (hl : BinaryLimit D E Λ)
    (hΛ : ∀ n, Optimal D (Λ n)) {q : ℕ → M}
    (hq : Tendsto q atTop (𝓝 p)) (hb : ∀ n, q n ∈ fullSurface D (Λ n)) :
    p ∈ fullSurface D E := by
  by_cases hp : (𝓡∂ 3).IsInteriorPoint p
  · have ho : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n:=∞) (by simp)
    have hs : ∀ᶠ n in atTop, q n ∈ surface D (Λ n) := by
      filter_upwards [hq.eventually (ho.mem_nhds hp)] with n hn
      exact (fullSurface_iff hn).mp (hb n)
    obtain ⟨f,hf⟩ := hl.interface hΛ hp hq hs
    exact Or.inl hf.mem
  exact Or.inr (by rw [← (𝓡∂ 3).compl_interior]; exact hp)

theorem BinaryLimit.free_traces {Λ : ℕ → Set M} (hl : BinaryLimit D E Λ)
    (he : Optimal D E) (hΛ : ∀ n, Optimal D (Λ n))
    (hp : p ∈ (𝓡∂ 3).interior M ∩ fullSurface D E) {q : ℕ → M}
    (hq : Tendsto q atTop (𝓝 p))
    (hb : ∀ n, q n ∈ (𝓡∂ 3).interior M ∩ fullSurface D (Λ n)) :
    Tendsto (fun n => freeTrace D (Λ n) (q n)) atTop (𝓝 (freeTrace D E p)) := by
  obtain ⟨f,hf⟩ := he.interface hp.1 ((fullSurface_iff hp.1).mp hp.2)
  choose g hg using fun n => (hΛ n).interface (hb n).1 ((fullSurface_iff (hb n).1).mp (hb n).2)
  rw [freeTrace_at hp.1 hf]
  exact (hl.traces hp.1 hΛ hf hq hg).congr'
    (Eventually.of_forall fun n => (freeTrace_at (hb n).1 (hg n)).symm)

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
