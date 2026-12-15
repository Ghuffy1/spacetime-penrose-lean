import JSPPenrose.CutSectionGreen
import JSPPenrose.CutSectionScore

/-! Signed flux convergence for a selected region, including its entire retained boundary. -/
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

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

attribute [local instance 3000] outsideMeasurable outsideBorel
variable {S E : Set X}

open SmoothInitialData Joint
variable {g η f : X → ℝ}
local notation "ι" => (Subtype.val : P.Outside → X)
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {W : CompactExhaustion X} [ConnectedSpace X]
    {hb : ((𝓡∂ 3).boundary X).Nonempty} {t : joint d e W}

theorem flux_limit (h : P.Represents hb t) (e' : AsymptoticEnd P.Outside)
    (hg : C∞ g) (he : SmoothUnit η) (hc : HasCompactSupport η) :
    Tendsto (signed d g η) (along t) (𝓝 (-wall (P.data d) (g ∘ ι) (η ∘ ι))) := by
  have h₁ : HasCompactSupport (d.scalarGreenIntegrand g η) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (green_support d g η)
  have ht := d.scalarGreenIntegrand_continuous hg he.1
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  have hi : Integrable (d.scalarGreenIntegrand g η) d.volume :=
    ht.integrable_of_hasCompactSupport h₁
  have ha := (volume_limit hb t ht h₁).sub_const (wall d g η)
  have hsum := integral_add_compl (s := {x | P.f x ≤ 0}) (μ := d.volume)
    (isClosed_le P.smooth.continuous continuous_const).measurableSet hi
  have hzero : {x | P.f x ≤ 0}ᶜ = {x | 0 < P.f x} := by ext; simp
  have hall : (∫ x, d.scalarGreenIntegrand g η x ∂d.volume) = wall d g η :=
    (d.integral_scalarGreenIntegrand_compact_test e g η hg he.1 hc).2.2
  rw [hzero,P.green_exterior d e' hg he.1 hc,hall] at hsum
  rw [Measure.restrict_congr_set h.volume,← hsum,sub_add_cancel_left] at ha
  refine ha.congr' (Eventually.of_forall fun p => ?_)
  change (∫ x in p.domain.region, d.scalarGreenIntegrand g η x ∂d.volume) - _ = _
  rw [hsum,weighted_green d p.domain hg he,wall,add_sub_cancel_right]
  rfl

theorem unit_flux (h : P.Represents hb t) (e' : AsymptoticEnd P.Outside)
    (hf : C∞ f) (hp : ∀ x, 0 ≤ f x) (hc : HasCompactSupport f)
    (hr : ∀ x ∈ tsupport f, ∂₃ P.f x ≠ 0) :
    Tendsto (signed d P.f (Joint.weight d P.f f)) (along t)
      (𝓝 (wallRead (P.data d) (f ∘ ι))) := by
  have hwc : HasCompactSupport (Joint.weight d P.f f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (weight_supp d P.f f)
  have h₀ (x : X) : 0 ≤ Joint.weight d P.f f x := div_nonneg (hp x) (d.tangentNorm_nonneg _ _)
  obtain ⟨c,hc',hs⟩ := rescale (Joint.weight_smooth d P.smooth hf hr) hwc h₀
  have ha := (P.flux_limit h e' P.smooth hs hwc.mul_left).const_mul c⁻¹
  have hw : Joint.weight d P.f f ∘ ι = Joint.weight (P.data d) (P.f ∘ ι) (f ∘ ι) := by
    funext x
    simp only [Joint.weight,Function.comp_apply,speed,data]
    rw [gradientNorm_pullback P.f P.smooth P.side P.reg d P.level P.f P.smooth]
  have he : wall (P.data d) (P.f ∘ ι) ((fun x => c * Joint.weight d P.f f x) ∘ ι) =
      c * wall (P.data d) (P.f ∘ ι) (Joint.weight d P.f f ∘ ι) := by
    simp only [wall,Function.comp_apply,mul_assoc,integral_const_mul]
  rw [he,← mul_neg,inv_mul_cancel_left₀ hc'.ne',hw,weight_wall (P.height d)] at ha
  refine ha.congr' (Eventually.of_forall fun p => ?_)
  simp only [signed,mul_assoc,integral_const_mul,inv_mul_cancel_left₀ hc'.ne']

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
