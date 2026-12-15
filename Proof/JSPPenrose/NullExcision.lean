import JSPPenrose.NullTrapped
import JSPPenrose.NullBallSpec

/-! A compact conformal change producing a trapped inner sphere implies strict timelikeness of the original charges. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open AsymptoticEnd WallExterior
variable {x : X} {f g : X → ℝ} {a s : ℝ}

variable (P : Section X) (hf : C∞ f) (hn : ∀ x, 0 ≤ f x) (hs : 0 ≤ s)

omit [ConnectedSpace X] in
lemma restrict_change (d : SmoothInitialData X) :
    P.data (d.conformalPerturbation f hf hn s hs) =
      (P.data d).conformalPerturbation (f ∘ (Subtype.val : P.Outside → X))
        (hf.comp P.incl) (fun x => hn x.val) s hs := by
  rfl

include hf in
omit [ConnectedSpace X] in
lemma normal_read (d : SmoothInitialData X) (p : BoundaryPoint P.Outside) :
    ∂₃ (f ∘ (Subtype.val : P.Outside → X)) p.val ((P.data d).boundaryUnitNormal.value p) =
      ∂₃ f p.val.val (d.unitGradient P.f p.val.val) := by
  rw [scalarDerivative_pullback P.f P.smooth P.side P.reg f hf]
  exact congrArg (∂₃ f p.val.val)
    (boundaryUnitNormal_pushforward P.f P.smooth P.side P.reg d P.level p)

theorem excision [ConnectedSpace P.Outside] (hK : HasCompactSupport f)
    (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hk : e.compactSet.Nonempty)
    (hi : d.HasIntegrableConstraints)
    (hb : ((𝓡∂ 3).boundary P.Outside).Nonempty)
    (hdec : ∀ x, 0 ≤ P.f x → (d.conformalPerturbation f hf hn s hs).intrinsicDominantEnergyAt x)
    (ht : ∀ x, P.f x = 0 → (1 + s*f x) *
      (d.levelMeanCurvature P.f x + HorizonSign.future.factor * d.levelTensorTrace P.f x) +
      4*s*∂₃ f x (d.unitGradient P.f x) ≤ 0)
    (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (hr : HalfInequality.{u}) : ‖q.momentum‖ < q.energy := by
  let D := d.conformalPerturbation f hf hn s hs
  have hm (x) (hx : x ∉ tsupport f) : D.metric.inner x = d.metric.inner x := by
    ext v w
    unfold D
    rw [conformalPerturbation,d.conformal_metric_inner,
      image_eq_zero_of_notMem_tsupport hx]
    simp
  have ht' (x) (hx : x ∉ tsupport f) : D.secondFundamentalForm x = d.secondFundamentalForm x := by
    ext v w
    unfold D
    rw [conformalPerturbation,d.conformal_secondFundamentalForm,
      image_eq_zero_of_notMem_tsupport hx]
    simp
  have hd' := e.hasRequiredDecay_of_eq_off_compact d D hd hK hm ht'
  have hi' := e.hasIntegrableConstraints_of_eq_off_compact d D hd hk hi hK hm ht'
  let Q := e.chargesOfEqOffCompact d D hd hK hm ht' q
  obtain ⟨a,Q',ha,hE,hp,-⟩ := P.charges Q hd' hk
  have hf' := P.complete (d.isComplete_conformalPerturbation f hf hn s hs hc)
  have hD : (P.data D).SatisfiesDominantEnergyCondition :=
    satisfiesDominantEnergyCondition_of_on_retained P.f P.smooth P.side P.reg D P.level hdec
  have hw (p : BoundaryPoint P.Outside) :
      (P.data D).boundaryUnitNormal.nullExpansion .future p ≤ 0 := by
    have hpos := affineConformalFactor_pos f hn s hs p.val.val
    apply nonpos_of_mul_nonpos_right _ (pow_pos hpos 3)
    unfold D
    rw [restrict_change P hf hn hs]
    have hu := (P.data d).conformalPerturbation_boundaryExpansion_weighted
      (f ∘ (Subtype.val : P.Outside → X)) (hf.comp P.incl) (fun x => hn x.val)
      s hs .future p
    rw [P.expansion,normal_read P hf] at hu
    exact hu.trans_le (ht p.val.val ((P.boundary _).mp p.property))
  have h := (trapped_bound hf' ha (P.integrable hb.choose hd' hk hi') hD hb
    (fun _ => .future) hw Q' hr).2
  rw [hp,hE] at h
  exact h

end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
