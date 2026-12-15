import JSPPenrose.StripTurning
import JSPPenrose.ExitTimeReverse
import JSPPenrose.TubeNormalizedVectors

/-! Time reversal in the normalized strip agrees locally with time reversal in the product metric coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}



open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

open ProductCollar
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
namespace FaceTube
variable (T : FaceTube X) (P : FaceProfile X σ D η) (A : DepthClock P.depth)

theorem normalized_exit_germ {x : ℝ × S} (hx : x ∈ (T.normalized P A).target)
    (ht : x.1 = -1) :
    ∀ᶠ y in 𝓝 x, T.exit P ((T.normalized P A).symm y) =
      (y.2,-(y.1 + 1 - P.depth y.2) / P.depth y.2) := by
  filter_upwards [(T.normalized P A).open_target.eventually_mem hx,
    A.inv_inner_near x.2 ht.le] with y hy he
  have hi := T.chart.left_inv (show A.chart.symm y ∈ T.chart.source from hy.2)
  change T.chart.symm ((T.normalized P A).symm y) = A.chart.symm y at hi
  rw [he] at hi
  refine Prod.ext ?_ ?_
  · rw [exit_value,hi]
  rw [exit_time,hi]

theorem turn_exit (hp : p ∈ (T.normalized P A).source)
    (ht : (T.normalized P A p).1 = -1) :
    (T.exit P ∘ stripTurn (T.normalized P A)) =ᶠ[𝓝 p] (reverseExit ∘ T.exit P) := by
  let e := T.normalized P A
  have hf := T.normalized_exit_germ P A (e.map_source hp) ht
  have ht' : ContinuousAt (turn ∘ e) p := turn_continuous.continuousAt.comp
    (f:=e) (e.continuousAt hp)
  have hv : turn (e p) = e p := turn_fixed ht
  have ha : Tendsto (turn ∘ e) (𝓝 p) (𝓝 (e p)) := by
    simpa only [ContinuousAt,Function.comp_apply,hv] using ht'
  filter_upwards [e.open_source.eventually_mem hp,(e.continuousAt hp).eventually hf,
    ha.eventually hf] with q hq hi hr
  change T.exit P (e.symm (e q)) = _ at hi
  rw [e.left_inv hq] at hi
  change T.exit P (e.symm (turn (e q))) = reverseExit (T.exit P q)
  change T.exit P (e.symm (turn (e q))) = _ at hr
  rw [hr,hi]
  refine Prod.ext rfl ?_
  have hne := (P.depth_pos (e q).2).ne'
  change -(-2-(e q).1+1-P.depth (e q).2) / P.depth (e q).2 =
    2 - (-((e q).1+1-P.depth (e q).2)/P.depth (e q).2)
  field_simp
  ring

end FaceTube

end JSPPenrose.FixedProfileJet.ExhaustionData
