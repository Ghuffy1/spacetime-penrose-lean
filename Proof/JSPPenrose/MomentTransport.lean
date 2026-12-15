import JSPPenrose.CompactStressFamily
import JSPPenrose.ConvexPatches

/-! Transport the affine moment remainder through overlapping convex patches. The change of support does not amplify the parameter scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

def Reduces (Ω : Set E) (B : T → ℝ) (g : Source) (K : Set E) : Prop :=
  ∀ F : T → Source, (∀ r, tsupport (F r).fn ⊆ K) →
    Jet B 1 (fun r => (F r).fn) →
    Solvable Ω B (fun r x => F r x - (F r).remainder g x)

variable {Ω K L : Set E} {g : Source}

theorem Patch.reduces (h : Patch Ω K) (hg : tsupport g.fn ⊆ K) (ht : g.total = 1) :
    Reduces Ω B g K := by
  intro F hs hf
  exact ⟨K,h.compact,h.inside,fun r => ((F r).joint g).stress,
    Source.stress_jet h.compact hs hg hf,fun r => (F r).stress_symmetric g,
    fun r => (F r).stress_local g h.compact.isClosed h.convex (hs r) hg,
    fun r => (F r).local_inverse g ht⟩

theorem Reduces.transfer (h : Reduces Ω B g K) (hl : Patch Ω L)
    {x : E} (hx : x ∈ interior K) (hy : x ∈ interior L) : Reduces Ω B g L := by
  have hi : x ∈ interior (K ∩ L) := by rw [interior_inter]; exact ⟨hx,hy⟩
  obtain ⟨d,hd,ht⟩ := bump_around hi
  intro F hs hf
  let R := fun r => (F r).remainder d
  have h₁ := hl.reduces (hd.trans inter_subset_right) ht F hs hf
  have hc (r : T) : tsupport (R r).fn ⊆ K :=
    ((F r).remainder_support d).trans (hd.trans inter_subset_left)
  have h₂ := h R hc (Source.remainder_jet d hl.compact hs hf.bound 1)
  apply (h₁.add h₂).congr
  intro r y
  have e : ((R r).remainder g).fn = ((F r).remainder g).fn :=
    Source.remainder_eq_of_moments g ((F r).remainder_total d ht)
      ((F r).remainder_moment d ht)
  change F r y - R r y + (R r y - (R r).remainder g y) = _
  rw [e]
  ring

def Reached (Ω : Set E) (B : T → ℝ) (g : Source) (x : E) : Prop :=
  ∀ K, Patch Ω K → x ∈ interior K → Reduces Ω B g K

theorem Reduces.reached (h : Reduces Ω B g K) {x : E} (hx : x ∈ interior K) :
    Reached Ω B g x := fun _ hl hy => h.transfer hl hx hy

theorem reached_all (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    {p x : E} (hp : p ∈ Ω) (h : Reached Ω B g p) (hx : x ∈ Ω) :
    Reached Ω B g x := by
  refine hc.induction₂' (fun u v => Reached Ω B g u → Reached Ω B g v)
    ?_ (fun _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁) hp hx h
  intro u hu
  obtain ⟨K,hk,hx⟩ := patch_around ho hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx)] with v hv
  exact ⟨fun h₁ => (h₁ K hk hx).reached hv,fun h₂ => (h₂ K hk hv).reached hx⟩

end JSPPenrose.RestCorrection
