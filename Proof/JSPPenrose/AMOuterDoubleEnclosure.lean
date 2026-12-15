import JSPPenrose.AMOuterSelectedNoInterior

/-! If the selected connected horizon is wholly interior, both null expansions vanish on one connected end enclosure. -/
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

def DoubleEnclosure (d : SmoothInitialData X) (e : AsymptoticEnd X) : Prop :=
  ∃ (C : ClosedSurface X) (R : EndEnclosure C ((𝓡∂ 3).boundary X) e),
    IsConnected C.carrier ∧ Disjoint ((𝓡∂ 3).boundary X) C.carrier ∧
    ∀ (s : HorizonSign) (x : C.carrier), (R.outwardNormal d).nullExpansion s x = 0

lemma DoubleEnclosure.trapped (h : DoubleEnclosure d e) :
    HasWeaklyTrappedEndEnclosure d ((𝓡∂ 3).boundary X) e := by
  obtain ⟨C,R,hC,hd,h⟩ := h
  exact ⟨C,R,hC.nonempty,hd,fun _ => ⟨.future,fun x _ => (h .future x).le⟩⟩

namespace Section
open Moments
variable (P : Section X) {W : CompactExhaustion X} [ConnectedSpace X]
    {hb : ((𝓡∂ 3).boundary X).Nonempty} {t : joint d e W}

theorem interior_double (h : P.Fits hb t) (ht : Selected hb t) (hd : e.HasRequiredDecay d)
    (hconn : IsPreconnected ((𝓡∂ 3).boundary P.Outside))
    (hi : ∀ x, P.f x = 0 → (𝓡∂ 3).IsInteriorPoint x) :
    DoubleEnclosure d e := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let : NoncompactSpace X := e.noncompactSpace_of_decay d hd
  let C := RegularLevelSurface.closedSurface P.f P.smooth hi P.reg P.level
  have he : C.carrier = {x | P.f x = 0} := rfl
  have hz (x : C.carrier) : P.f x.val = 0 := he.subset x.property
  have hp (x : C.carrier) := hi x.val (hz x)
  obtain ⟨hf,hr⟩ := regular_sublevel_region d P.smooth P.reg hi
  let R : CompactEnclosure C ((𝓡∂ 3).boundary X) :=
    ⟨{x | P.f x ≤ 0},P.compact,fun _ hx => P.nonpos hx,fun _ hx =>
      (show P.f _ = 0 from he.subset hx).le,(hf.trans he.symm).subset⟩
  have hf' : frontier R.region = C.carrier := hf.trans he.symm
  have hn : C.carrier.Nonempty := by
    obtain ⟨x,hx⟩ := P.level_nonempty hb
    exact ⟨x.val,he.symm.subset ((P.boundary _).mp hx)⟩
  have hu : Disjoint ((𝓡∂ 3).boundary X) C.carrier := disjoint_left.mpr fun x hx hy =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hi x (he.subset hy)) hx
  let : ConnectedSpace P.Outside := P.selected_connected h hd
  have hc : IsConnected R.regionᶜ := by
    have hm : R.regionᶜ = (Subtype.val : P.Outside → X) '' (𝓡∂ 3).interior P.Outside := by
      ext x
      constructor
      · intro hx
        have h' : 0 < P.f x := lt_of_not_ge hx
        exact ⟨⟨x,h'.le⟩,(P.positive _).mpr h',rfl⟩
      rintro ⟨x,hx,rfl⟩
      exact ((P.positive x).mp hx).not_ge
    rw [hm]
    exact manifoldInterior_isConnected.image _ continuous_subtype_val.continuousOn
  have hb' : IsPreconnected C.carrier := by
    have hm : C.carrier = (Subtype.val : P.Outside → X) '' (𝓡∂ 3).boundary P.Outside := by
      ext x
      constructor
      · intro hx
        have h' : P.f x = 0 := he.subset hx
        exact ⟨⟨x,h'.ge⟩,(P.boundary _).mpr h',rfl⟩
      rintro ⟨x,hx,rfl⟩
      exact he.symm.subset ((P.boundary x).mp hx)
    rw [hm]
    exact hconn.image _ continuous_subtype_val.continuousOn
  obtain ⟨r,hR,hk,ha⟩ := e.exists_trim_avoiding_compact d hd (hb.mono e.boundary_subset) P.compact
  let T : EndEnclosure C ((𝓡∂ 3).boundary X) e :=
    ⟨R,hr,hf',hp,hc,r+1,by linarith,fun x hx h' => ha h' (e.outerTail_antitone
      (le_add_of_nonneg_right zero_le_one) hx)⟩
  refine ⟨C,T,⟨hn,hb'⟩,hu,?_⟩
  let N := R.outwardNormal d hr hf' hp
  have hv (x : C.carrier) : d.unitGradient P.f (C.embedded.map x) = N.value x := by
    have ha := hf'.trans C.range_embedded.symm
    symm
    apply C.embedded.outwardUnitNormal_value_eq d R.region hr ha hp x (function:=P.f)
    filter_upwards [regular_near d P.smooth (P.reg x.val (hz x))] with y hy
    exact ⟨P.smooth y,hy,Iff.rfl,by rw [C.range_embedded,he]; rfl⟩
  intro s x
  have hh := N.nullExpansion_eq_levelExpansion P.f x (P.smooth _) (P.reg _ (hz x))
    (Eventually.of_forall hv) s
  obtain ⟨hm,hk⟩ := P.free_equations h ht (hp x) (hz x)
  change N.nullExpansion s x = d.levelMeanCurvature P.f x.val +
    s.factor * d.levelTensorTrace P.f x.val at hh
  rw [hm,hk,mul_zero,add_zero] at hh
  exact hh

end Section

end Robinson.Cuts
end JSPPenrose.FixedProfileJet.ExhaustionData
