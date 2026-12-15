import JSPPenrose.CutSectionVolume
import JSPPenrose.CutSectionFields
import JSPPenrose.CutWallDomination

/-! The exterior Green integral and the flux across its boundary, with the inward defining function. -/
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

theorem map_volume (d : SmoothInitialData X) (e' : AsymptoticEnd P.Outside) :
    (P.data d).volume.map ι = d.volume.restrict {x | 0 < P.f x} := by
  ext S hS
  rw [Measure.map_apply P.me.measurable hS,P.volume e' d (hS.preimage P.me.measurable),
    Measure.restrict_apply hS]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hp⟩
    exact ⟨hz,hp⟩
  · rintro ⟨hx,hp⟩
    exact ⟨⟨⟨x,le_of_lt hp⟩,hx,rfl⟩,hp⟩

theorem compactSupport (hf : HasCompactSupport f) : HasCompactSupport (f ∘ ι) := by
  apply IsCompact.of_isClosed_subset (P.emb.isCompact_preimage hf) (isClosed_tsupport _)
  exact closure_minimal (fun _ h => subset_closure h)
    ((isClosed_tsupport f).preimage continuous_subtype_val)

theorem height (d : SmoothInitialData X) : BoundaryHeight (P.data d) (P.f ∘ ι) := by
  refine ⟨P.smooth.comp P.incl,fun y => y.property,fun z => (P.boundary _).mp z.property,?_⟩
  intro z
  have hn := P.deriv P.smooth z.val (P.reg z.val.val ((P.boundary _).mp z.property))
  rw [P.normal,(P.data d).unitGradient_derivative hn]
  exact (P.data d).gradient_norm_pos hn

theorem green (d : SmoothInitialData X) (hg : C∞ g) (hη : C∞ η) :
    (P.data d).scalarGreenIntegrand (g ∘ ι) (η ∘ ι) =
      d.scalarGreenIntegrand g η ∘ ι := by
  funext z
  simp only [scalarGreenIntegrand,Function.comp_apply,data]
  rw [scalarDerivative_pullback P.f P.smooth P.side P.reg η hη,
    gradient_pushforward P.f P.smooth P.side P.reg d P.level g hg,
    laplacian_pullback P.f P.smooth P.side P.reg d P.level g hg]

theorem green_exterior (d : SmoothInitialData X) (e' : AsymptoticEnd P.Outside)
    (hg : C∞ g) (hη : C∞ η) (hc : HasCompactSupport η) :
    (∫ x in {x | 0 < P.f x}, d.scalarGreenIntegrand g η x ∂d.volume) =
      wall (P.data d) (g ∘ ι) (η ∘ ι) := by
  rw [← P.map_volume d e',integral_map P.me.measurable.aemeasurable
    (d.scalarGreenIntegrand_continuous hg hη).aestronglyMeasurable]
  change (∫ x, (d.scalarGreenIntegrand g η ∘ ι) x ∂(P.data d).volume) = _
  rw [← P.green d hg hη]
  exact ((P.data d).integral_scalarGreenIntegrand_compact_test e' (g ∘ ι) (η ∘ ι)
    (hg.comp P.incl) (hη.comp P.incl) (P.compactSupport hc)).2.2

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
