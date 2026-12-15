import JSPPenrose.PolynomialCompact

/-! Boundary expansion only requires a metric germ and a pointwise second fundamental form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

local notation "J" => SpatialIndex
local notation "𝑔" => d.metric.inner
variable {o : X} {P : Local.Window o} {D : ℝ → SmoothInitialData X} {A : Operator X}
  {Y Z : ℝ → SpatialVectorField X} {U : SpatialVectorField X}

namespace Face

open RestCorrection
variable {d' : SmoothInitialData X} {z : BoundaryPoint X}
  {r : ℝ} {s : HorizonSign}

def replaceTensor (d d' : SmoothInitialData X) : SmoothInitialData X :=
  { d' with metric := d.metric }

omit [T2Space X]

lemma coincident (hg : ∀ᶠ y in 𝓝 x, d.metric.inner y = d'.metric.inner y) :
    SameNear d (replaceTensor d' d) x := ⟨hg,Eventually.of_forall fun _ => rfl⟩

lemma fixed_normal (hg : ∀ᶠ y in 𝓝 z.val, d.metric.inner y = d'.metric.inner y) :
    d.boundaryUnitNormal.value z = d'.boundaryUnitNormal.value z :=
  (coincident hg).normal

lemma trace_near (hg : ∀ᶠ y in 𝓝 x, d.metric.inner y = d'.metric.inner y)
    (hk : d.secondFundamentalForm x = d'.secondFundamentalForm x) :
    d.intrinsicTrace d.secondFundamentalForm x =
      d'.intrinsicTrace d'.secondFundamentalForm x := by
  let B := Module.finBasis ℝ (SpatialTangent x)
  rw [d.intrinsicTrace_eq_basis _ x B,d'.intrinsicTrace_eq_basis _ x B]
  have hb : d.metricInBasis x B = d'.metricInBasis x B := by
    unfold SmoothInitialData.metricInBasis
    rw [hg.self_of_nhds]
  rw [hb,hk]

lemma fixed_expansion (hg : ∀ᶠ y in 𝓝 z.val, d.metric.inner y = d'.metric.inner y)
    (hk : d.secondFundamentalForm z.val = d'.secondFundamentalForm z.val)
    (s : HorizonSign) :
    d.boundaryUnitNormal.nullExpansion s z = d'.boundaryUnitNormal.nullExpansion s z := by
  let n := d.boundaryUnitNormal.extension z
  have hs : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (n y)) z.val :=
    (d.boundaryUnitNormal.extension_smooth z).mdifferentiableAt (by simp)
  have ha : ∀ᶠ y in 𝓝 z, n y.val = d.boundaryUnitNormal.value y :=
    d.boundaryUnitNormal.extension_agrees z
  have hb : ∀ᶠ y in 𝓝 z, n y.val = d'.boundaryUnitNormal.value y := by
    filter_upwards [ha,continuous_subtype_val.continuousAt.eventually
      (eventually_eventually_nhds.mpr hg)] with y hy h'
    exact hy.trans (fixed_normal (z := y) h')
  rw [d.boundaryUnitNormal.nullExpansion_eq_of_extension s z n hs ha,
    d'.boundaryUnitNormal.nullExpansion_eq_of_extension s z n hs hb,
    EmbeddedSurface.nullExpansion_eq,EmbeddedSurface.nullExpansion_eq,
    EmbeddedSurface.meanCurvature_eq,EmbeddedSurface.meanCurvature_eq]
  have hc : d.connection n z.val = d'.connection n z.val := (coincident hg).connection hs
  change LinearMap.trace ℝ (SpatialTangent z.val) (d.connection n z.val).toLinearMap -
      d.metric.inner z.val (n z.val) (d.connection n z.val (n z.val)) +
      s.factor * (d.intrinsicTrace d.secondFundamentalForm z.val -
      d.secondFundamentalForm z.val (n z.val) (n z.val)) = _
  rw [hc,trace_near hg hk,hg.self_of_nhds,hk]
  rfl

end Face

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
