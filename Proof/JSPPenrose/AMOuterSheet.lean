import JSPPenrose.AMOuterCut
import JSPPenrose.AMOuterGeneric
import JSPPenrose.AMOuterSide

/-! A local containing sheet automatically has the correct side and expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


open SmoothWindow TopologicalSpace
variable [T2Space M] {f : M → ℝ}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign} {σ : HorizonSign} {μ b : ℝ}

/-- Local containment, expressed without an orientation or a curvature
equation. Equality with the local zero set follows from the two sides. -/
def SingleSheet (E : Set M) : Prop :=
  ∀ p ∈ frontier E, ∃ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f ∧
    mvfderiv (I:=𝓡∂ 3) f p ≠ 0 ∧ (∀ᶠ z in 𝓝 p, z ∈ frontier E → f z = 0)

theorem defines_of_side (data : SmoothInitialData M)
    (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (hs : ∀ᶠ z in 𝓝 p, z ∈ E ↔ f z ≤ 0) :
    ∀ᶠ z in 𝓝 p, Defines E f z := by
  have ho : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n:=∞) (by simp)
  filter_upwards [ho.mem_nhds hi,regular_near data hf hr,eventually_eventually_nhds.mpr hs]
    with z hz hv h
  refine ⟨hf z,h.self_of_nhds,fun he => ?_,fun _ => hv⟩
  refine (h.self_of_nhds.mp (interior_subset he)).lt_of_ne fun heq => ?_
  exact (local_sublevel_mem_closure_interior_and_frontier data hz heq hv
    (h.mono fun x hx => ⟨hf x,hx⟩)).2.2 he

theorem SingleSheet.orient (h : SingleSheet E) (data : SmoothInitialData M)
    (he : closure (interior E) = E) (hi : frontier E ⊆ (𝓡∂ 3).interior M) :
    AtFront E := by
  intro p hp
  obtain ⟨f,hf,hr,hz⟩ := h p hp
  rcases choose_side he hp (hi hp) hf hr hz with hs|hs
  · exact ⟨f,defines_of_side data (hi hp) hf hr hs⟩
  exact ⟨-f,defines_of_side data (hi hp) hf.neg (by rw [mvfderiv_neg]; exact neg_ne_zero.mpr hr)
    (hs.mono fun z h => by simpa only [Pi.neg_apply,neg_nonpos] using h)⟩

variable [SigmaCompactSpace M]

theorem cut_of_sheet (hi : SearchInterval data B σ μ b D)
    (hk : -b < k) (hn : k < 0) (hf : FreeLevel data σ.factor k)
    (h : SingleSheet (supportRegion data σ.factor k D)) :
    ∃ f, Cut f ∧ body f = supportRegion data σ.factor k D ∧
      ∀ p, f p = 0 → lev data σ f p = k := by
  have hs := hi _ hk.le hn
  have hI : frontier (supportRegion data σ.factor k D) ⊆ (𝓡∂ 3).interior M :=
    fun _ hp => hs.interior_point hp
  obtain ⟨f,hf',he⟩ := exists_cut hs.compact_region hI
    (h.orient data (regular_closed hi hk hn hf) hI)
  refine ⟨f,hf',he,?_⟩
  intro p hp
  have hh : p ∈ frontier (supportRegion data σ.factor k D) := by
    rw [← he,(hf'.front data).1]; exact hp
  have hr := hf'.regular p hp
  have hd : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 f p := (hf'.smooth _).of_le (by simp)
  apply le_antisymm (hs.outer hh hd hr ?_) (hs.inner hh hd hr ?_)
  · rw [← he,hp]
    exact Eventually.of_forall fun _ => id
  rw [← he,hp]
  exact Eventually.of_forall fun _ => id

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
