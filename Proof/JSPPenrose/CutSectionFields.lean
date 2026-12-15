import JSPPenrose.CutSection
import JSPPenrose.WallExteriorScalarGeometry
import JSPPenrose.WallExteriorBoundaryNormal
import JSPPenrose.LevelSetMeanCurvature
import JSPPenrose.LevelMeanCurvatureVariation
import JSPPenrose.LevelTensorTrace

/-! The normal, mean curvature and tangential tensor trace agree with the ambient regular level even at the retained original components. -/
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

theorem deriv {g : X → ℝ} (hg : C∞ g) (y : P.Outside)
    (h : mvfderiv (I := 𝓡∂ 3) g y.val ≠ 0) :
    mvfderiv (I := 𝓡∂ 3) (g ∘ (Subtype.val : P.Outside → X)) y ≠ 0 :=
  scalarDerivative_pullback_nonzero P.f P.smooth P.side P.reg g hg y h

theorem trace (d : SmoothInitialData X) {g : X → ℝ} (hg : C∞ g) (y : P.Outside) :
    (P.data d).levelTensorTrace (g ∘ (Subtype.val : P.Outside → X)) y =
      d.levelTensorTrace g y.val := by
  have ht : (P.data d).intrinsicTrace (P.data d).secondFundamentalForm y =
      d.intrinsicTrace d.secondFundamentalForm y.val :=
    tensorTrace_pullback P.f P.smooth P.side P.reg d P.level y
  rw [SmoothInitialData.levelTensorTrace,SmoothInitialData.levelTensorTrace,ht]
  let v := (P.data d).unitGradient (g ∘ (Subtype.val : P.Outside → X)) y
  let F := mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : P.Outside → X) y
  have h : F v = d.unitGradient g y.val :=
    unitGradient_pushforward P.f P.smooth P.side P.reg d P.level g hg y
  change _ - d.secondFundamentalForm y.val (F v) (F v) = _
  rw [h]

open SmoothInitialData

theorem normal (d : SmoothInitialData X) (p : BoundaryPoint P.Outside) :
    (P.data d).boundaryUnitNormal.value p =
      (P.data d).unitGradient (P.f ∘ (Subtype.val : P.Outside → X)) p.val :=
  boundaryUnitNormal_eq_unitGradient P.f P.smooth P.side P.reg d P.level p

theorem boundary_trace (d : SmoothInitialData X) (p : BoundaryPoint P.Outside) :
    (P.data d).boundarySurface.embedded.tangentialTrace (P.data d) p
      ((P.data d).boundaryUnitNormal.value p) = d.levelTensorTrace P.f p.val.val := by
  rw [EmbeddedSurface.tangentialTrace_eq,P.normal]
  exact P.trace d P.smooth p.val

theorem mean (d : SmoothInitialData X) (p : BoundaryPoint P.Outside) :
    (P.data d).boundaryUnitNormal.meanCurvature p = d.levelMeanCurvature P.f p.val.val := by
  have hn := P.deriv P.smooth p.val (P.reg p.val.val ((P.boundary _).mp p.property))
  have he := (P.data d).boundaryUnitNormal.meanCurvature_eq_levelSet p
    (P.smooth.comp P.incl).contMDiffAt hn
    (Eventually.of_forall fun x => (P.normal d x).symm)
  rw [he]
  unfold data
  rw [laplacian_pullback P.f P.smooth P.side P.reg d P.level P.f P.smooth,
    hessianUnitGradient_pullback P.f P.smooth P.side P.reg d P.level P.f P.smooth,
    gradientNorm_pullback P.f P.smooth P.side P.reg d P.level P.f P.smooth]
  rfl

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
