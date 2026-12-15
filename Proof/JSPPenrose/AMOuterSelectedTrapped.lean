import JSPPenrose.CutSelectedExterior
import JSPPenrose.CutSectionSign
import JSPPenrose.TrappedEnclosure

/-! An entirely interior selected boundary is a nonempty weakly trapped enclosure. -/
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

theorem interior_trapped (h : P.Fits hb t) (ht : Selected hb t) (hd : e.HasRequiredDecay d)
    (hi : ∀ x, P.f x = 0 → (𝓡∂ 3).IsInteriorPoint x) :
    HasWeaklyTrappedEndEnclosure d ((𝓡∂ 3).boundary X) e := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let : NoncompactSpace X := e.noncompactSpace_of_decay d hd
  apply (hasWeaklyTrappedEndEnclosure_iff_regular d _ e hd (hb.mono e.boundary_subset)).mpr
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
  refine ⟨C,R,hr,hf',hp,hn,hu,?_⟩
  let N := R.outwardNormal d hr hf' hp
  have hv (x : C.carrier) : d.unitGradient P.f (C.embedded.map x) = N.value x := by
    have ha := hf'.trans C.range_embedded.symm
    symm
    apply C.embedded.outwardUnitNormal_value_eq d R.region hr ha hp x (function:=P.f)
    filter_upwards [regular_near d P.smooth (P.reg x.val (hz x))] with y hy
    exact ⟨P.smooth y,hy,Iff.rfl,by rw [C.range_embedded,he]; rfl⟩
  intro a
  refine ⟨.future,fun x _ => ?_⟩
  have hh := N.nullExpansion_eq_levelExpansion P.f x (P.smooth _) (P.reg _ (hz x))
    (Eventually.of_forall hv) .future
  obtain ⟨hm,hk⟩ := P.free_equations h ht (hp x) (hz x)
  change N.nullExpansion .future x = d.levelMeanCurvature P.f x.val +
    HorizonSign.future.factor * d.levelTensorTrace P.f x.val at hh
  rw [hm,hk,mul_zero,add_zero] at hh
  exact hh.le

end Section

end Robinson.Cuts
end JSPPenrose.FixedProfileJet.ExhaustionData
