import JSPPenrose.AMOuterSelectedTrapped

/-! With preconnected exterior boundary and no trapped end enclosure, the retained manifold is the whole ambient space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {E S : Set X} {x : X} {f g : X → ℝ}

namespace Section
open Moments
variable (P : Section X) {W : CompactExhaustion X} [ConnectedSpace X]
    {hb : ((𝓡∂ 3).boundary X).Nonempty} {t : joint d e W}

theorem all_old (h : P.Fits hb t) (ht : Selected hb t) (hd : e.HasRequiredDecay d)
    (hconn : IsPreconnected ((𝓡∂ 3).boundary P.Outside))
    (hout : ¬ HasWeaklyTrappedEndEnclosure d ((𝓡∂ 3).boundary X) e)
    (x : X) (hx : P.f x = 0) : (𝓡∂ 3).IsBoundaryPoint x := by
  let : PreconnectedSpace (BoundaryPoint P.Outside) :=
    isPreconnected_iff_preconnectedSpace.mp hconn
  have ha (y : X) (hy : P.f y = 0) :
      ∃ z : BoundaryPoint P.Outside, z.val.val = y :=
    ⟨⟨⟨y,hy.ge⟩,(P.boundary _).mpr hy⟩,rfl⟩
  rcases isClopen_iff.mp P.clopen with he|he
  · exfalso
    apply hout
    apply P.interior_trapped h ht hd
    intro y hy
    obtain ⟨z,rfl⟩ := ha y hy
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr fun h' =>
      (show z ∈ (∅ : Set (BoundaryPoint P.Outside)) from he.subset h').elim
  obtain ⟨z,rfl⟩ := ha x hx
  exact show z ∈ P.old from he.symm.subset trivial

theorem whole_outside (h : P.Fits hb t) (ht : Selected hb t) (hd : e.HasRequiredDecay d)
    (hconn : IsPreconnected ((𝓡∂ 3).boundary P.Outside))
    (hout : ¬ HasWeaklyTrappedEndEnclosure d ((𝓡∂ 3).boundary X) e) :
    ∀ x, 0 ≤ P.f x := by
  let : NoncompactSpace X := e.noncompactSpace_of_decay d hd
  have ho : IsOpen {x | 0 ≤ P.f x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rcases (show 0 ≤ P.f x from hx).eq_or_lt with he|he
    · exact (P.wall_side (p:=⟨x,P.all_old h ht hd hconn hout x he.symm⟩) he.symm).mono
        fun _ hy => hy.1
    exact (P.smooth.continuous.continuousAt.eventually_const_lt he).mono fun y hy => hy.le
  obtain ⟨x,_⟩ := P.level_nonempty hb
  have he := IsClopen.eq_univ ⟨P.closed,ho⟩ ⟨x.val,x.property⟩
  exact fun y => he.symm.subset (mem_univ y)

theorem selected_no_interior (h : P.Fits hb t) (ht : Selected hb t) (hd : e.HasRequiredDecay d)
    (hconn : IsPreconnected ((𝓡∂ 3).boundary P.Outside))
    (hout : ¬ HasWeaklyTrappedEndEnclosure d ((𝓡∂ 3).boundary X) e) :
    d.volume (Joint.region hb t) = 0 := by
  rw [measure_congr h.volume]
  exact measure_mono_null (fun y hy => P.all_old h ht hd hconn hout y
    (le_antisymm hy (P.whole_outside h ht hd hconn hout y))) (d.volume_boundary e)

end Section

end Robinson.Cuts
end JSPPenrose.FixedProfileJet.ExhaustionData
