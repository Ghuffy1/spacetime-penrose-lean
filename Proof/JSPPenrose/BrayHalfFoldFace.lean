import JSPPenrose.BrayHalfFoldCommuting
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfFoldFaceMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldFaceBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldFaceDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldFaceDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)


theorem port_regular (hz : z ∈ (A.port s).source)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f)
    (hr : mvfderiv (I := I₃) f (A.port s z) ≠ 0)
    (he : u =ᶠ[𝓝 z] f ∘ (A.port s)) : mvfderiv (I := I₃) u z ≠ 0 := by
  have ht := (A.port s).map_source hz
  have hu := ((hf _).comp z (A.port_at hz)).congr_of_eventuallyEq he
  have he' : u ∘ (A.port s).symm =ᶠ[𝓝 (A.port s z)] f := by
    have hh : u =ᶠ[𝓝 ((A.port s).symm (A.port s z))] f ∘ (A.port s) := by
      rwa [(A.port s).left_inv hz]
    filter_upwards [(A.port s).open_target.eventually_mem ht,
      ((A.port s).continuousAt_symm ht).eventually hh] with y hy hy'
    rw [comp_apply,hy',comp_apply,(A.port s).right_inv hy]
  intro hd
  have hl := mvfderiv_comp_of_eq (hu.mdifferentiableAt (by simp))
    ((A.port_back_at ht).mdifferentiableAt (by simp)) ((A.port s).left_inv hz)
  have hd' : mvfderiv (I:=I₃) u ((A.port s).symm (A.port s z)) = 0 := by
    rwa [(A.port s).left_inv hz]
  rw [hd',ContinuousLinearMap.zero_comp] at hl
  apply hr
  exact (show mvfderiv (I:=I₃) f (A.port s z) =
    mvfderiv (I:=I₃) (u ∘ (A.port s).symm) (A.port s z) from
      he'.symm.mfderiv_eq (I:=I₃) (I':=𝓘(ℝ,ℝ))).trans hl

def EvenValue (f : M → ℝ) : Prop := ∀ p ∈ A.O, f (A.R p) = f p

structure Face (K : Set M) (f : M → ℝ) : Prop where
  closed : IsClosed K
  front : K ⊆ frontier U
  smooth : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f
  regular : ∀ x ∈ K, mvfderiv (I := I₃) f x ≠ 0
  odd : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f (A.R y) = -f y
  isolated : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 0 → y ∈ K

variable {A}

theorem EvenValue.port (h : A.EvenValue f) (hz : z ∈ (A.port s).source) :
    f (A.port s z) = f (A.folded z) := by
  by_cases hx : z ∈ closure (A.half s)
  · rw [A.half_port hx]
  have hn : z ∉ closedSide U s := fun he => hx ((A.half_closure s).symm.subset he)
  have ho : A.folded z ∈ A.O :=
    (show z ∈ A.window s from hz).resolve_left (fun hh => hx (subset_closure hh))
  change f (A.read s z) = _
  rw [A.read_neg hn]
  exact h _ ho

theorem EvenValue.germ (h : A.EvenValue f) (hz : z ∈ (A.port s).source) :
    f ∘ A.folded =ᶠ[𝓝 z] f ∘ (A.port s) := by
  filter_upwards [(A.port s).open_source.eventually_mem hz] with y hy
  exact (h.port hy).symm

theorem EvenValue.smooth (h : A.EvenValue f) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ (f ∘ A.folded) := by
  intro z
  obtain ⟨s,hz⟩ := A.port_cover z
  exact ((hf _).comp z (A.port_at hz)).congr_of_eventuallyEq (h.germ hz)

theorem EvenValue.lift (h : B.EvenValue f) (hc : A.Compatible B)
    (hs : (U ∩ V).Nonempty) : (hc.lift hs).EvenValue (f ∘ A.folded) := by
  intro z hz
  change f (A.folded (A.action B z)) = f (A.folded z)
  rw [hc.action_folded hz]
  exact h _ hz

theorem Face.lift (h : B.Face K f) (hc : A.Compatible B)
    (hs : (U ∩ V).Nonempty) (hi : A.Invariant K) (he : A.EvenValue f) :
    (hc.lift hs).Face (A.folded ⁻¹' K) (f ∘ A.folded) := by
  refine ⟨h.closed.preimage A.folded.continuous,?_,he.smooth h.smooth,?_,?_,?_⟩
  · intro z hz
    obtain ⟨s,hs'⟩ := A.port_cover z
    exact (hc.side.front_port B.open_side hs').mpr (h.front ((hi.port hs').mpr hz))
  · intro z hz
    obtain ⟨s,hs'⟩ := A.port_cover z
    exact A.port_regular hs' h.smooth (h.regular _ ((hi.port hs').mpr hz)) (he.germ hs')
  · intro z hz
    filter_upwards [(A.folded.continuous.tendsto z).eventually (h.odd _ hz),
      (B.open_room.preimage A.folded.continuous).eventually_mem (B.front (h.front hz))]
      with y hy hy'
    change f (A.folded (A.action B y)) = -f (A.folded y)
    rw [hc.action_folded hy',hy]
  exact fun z hz => (A.folded.continuous.tendsto z).eventually (h.isolated _ hz)

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
