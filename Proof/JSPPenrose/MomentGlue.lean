import JSPPenrose.MomentUnique

/-! Local representatives determine a single smooth lapse and shift across all charts and boundary points. -/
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


lemma Law.transfer (H : Law M w R s) (he : ∀ y ∈ s, R.u y = Q.u y ∧ R.Y y = Q.Y y) :
    Law M w Q s := by
  intro a p ha hp f hf ht
  obtain ⟨hb,hi⟩ := H a p ha hp f hf ht
  refine ⟨hb,hi.trans ?_⟩
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases h : y ∈ tsupport f
  · simp only [(he y (ht h)).1,(he y (ht h)).2]
  · simp [image_eq_zero_of_notMem_tsupport h]

theorem glued (H : LocalTests M w) (hw : C∞ w) (hpos : ∀ x, 0 < w x) :
    ∃ R : Potentials d, ∀ x, ∃ s ∈ 𝓝 x, Law M w R s := by
  choose G S ho hx he using local_law H hw hpos
  let a := fun x => (G x).u x
  let Y : SpatialVectorField X := fun x => (G x).Y x
  have hn (x : X) := (ho x).mem_nhds (hx x)
  have ha (x : X) (y : X) (hy : y ∈ S x) : (G x).u y = a y ∧ (G x).Y y = Y y :=
    (he x).unique (he y) ((ho x).mem_nhds hy) (hn y)
  have h₁ : C∞ a := by
    intro x
    apply ((G x).lapse x).congr_of_eventuallyEq
    filter_upwards [hn x] with y hy
    exact (ha x y hy).1.symm
  have h₂ : Regular Y := by
    intro x
    apply ((G x).shift x).congr_of_eventuallyEq
    filter_upwards [hn x] with y hy
    exact congrArg (fun v => TotalSpace.mk' SpatialPoint y v) (ha x y hy).2.symm
  exact ⟨⟨a,Y,h₁,h₂⟩,fun x => ⟨S x,hn x,(he x).transfer (ha x)⟩⟩

end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
