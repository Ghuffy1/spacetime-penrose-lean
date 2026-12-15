import JSPPenrose.MomentDensity

/-! From the interior test equations alone, each point admits a local physical representative including its smooth extension to the boundary. -/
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

namespace Local
open ContinuousLinearMap
variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
    {s t : Set X} {Q : Potentials d}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000


def Law (M : Separation.State (Slots d)) (w : X → ℝ) (R : Potentials d) (s : Set X) : Prop :=
  ∀ (a : X → ℝ) (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ),
    C∞ a → smoothCovector p → ∀ f, InteriorTest f → tsupport f ⊆ s →
    Bdd (test (d := d) w a p f) ∧
    M.L (test w a p f) = ∫ x, f x * (R.u x * a x + p x (R.Y x)) ∂d.volume

theorem local_law (H : LocalTests M w) (hw : C∞ w) (hpos : ∀ x, 0 < w x) (x : X) :
    ∃ (R : Potentials d) (s : Set X), IsOpen s ∧ x ∈ s ∧ Law M w R s := by
  obtain ⟨P⟩ := window x
  obtain ⟨r,hr,h⟩ := P.smooth_components H hw hpos
  choose b hb he using h
  have B : P.Readout M w r b := ⟨hb,he⟩
  obtain ⟨R,hR⟩ := P.match_near d hb
  have hn : {y | P.Room r y ∧ P.Matches d b R y} ∈ 𝓝 x := (P.room hr).and hR
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp hn
  refine ⟨R,s,ho,hx,?_⟩
  intro a p ha hp f hf ht
  have hu := ht.trans hs
  exact ⟨P.bounded d hw hpos ha hp hf (fun y hy => (hu hy).1.1),
    B.identity hf (fun y hy => (hu hy).1) (fun y hy => (hu hy).2) ha hp⟩

end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
