import JSPPenrose.MomentDerivative
import JSPPenrose.InteriorEllipticChart

/-! Every smooth compact interior test in the chart pushes to a globally smooth coordinate test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Local
open Patch
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 140000
local notation "E" => SpatialPoint
local notation "J" => SpatialIndex
local notation "Half" => Set.range (𝓡∂ 3)
local notation "Ω" => interior (Set.range (𝓡∂ 3))
variable {o : X} {z : E} {u v : E → ℝ} {i j k : J}
local notation "C" => extChartAt (𝓡∂ 3) o
local notation "D" => fderiv ℝ

namespace Window
variable (P : Window o)


variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
open ContinuousLinearMap
open JetRegularity (Lower Test)


local notation "I₀" => interiorSmoothCoordinateChart o
local notation "U₀" => SmoothCoordinateChart.chart (interiorSmoothCoordinateChart o)
variable {r : ℝ}

def Room (P : Window o) (r : ℝ) (x : X) := P.Flat x ∧ C x ∈ ball (C o) r

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma room (hr : 0 < r) : ∀ᶠ x in 𝓝 o, P.Room r x :=
  P.near.and ((continuousAt_extChartAt o).eventually (ball_mem_nhds _ hr))

variable {P}

lemma source (hf : InteriorTest f) (hu : ∀ y ∈ tsupport f, P.Room r y) :
    tsupport f ⊆ (U₀).source := by
  intro y hy
  have hs := (hu y hy).1.1
  refine ⟨hs,?_⟩
  exact ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 3) o) (by simpa only [extChartAt_source] using hs)).mp
      (hf.2.2 hy)

def push (o : X) (f : X → ℝ) :=
  (interiorEuclideanChart o).target.indicator (f ∘ (interiorEuclideanChart o).symm)

lemma push_eq (hz : z ∈ (U₀).target) :
    push o f z = f ((U₀).symm z) :=
  indicator_of_mem hz _

lemma push_support (hf : InteriorTest f) (hs : tsupport f ⊆ (U₀).source) :
    tsupport (push o f) ⊆ (U₀) '' tsupport f := by
  apply closure_minimal _ (hf.2.1.isCompact.image_of_continuousOn
    ((U₀).continuousOn.mono hs)).isClosed
  intro z hz
  by_cases h : z ∈ (U₀).target
  · exact ⟨(U₀).symm z,subset_closure (show f ((U₀).symm z) ≠ 0 by
      rw [← push_eq (f := f) h];exact hz),(U₀).right_inv h⟩
  exact False.elim (hz (indicator_of_notMem h _))

lemma push_reg (hf : InteriorTest f) (hs : tsupport f ⊆ (U₀).source) :
    ContDiff ℝ ∞ (push o f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ (U₀).target
  · apply ((I₀).scalar_contDiffAt f hf.1 hz).congr_of_eventuallyEq
    filter_upwards [(U₀).open_target.mem_nhds hz] with y hy
    exact push_eq hy
  have hn : z ∉ tsupport (push o f) := by
    intro h
    obtain ⟨y,hy,rfl⟩ := push_support hf hs h
    exact hz ((U₀).map_source (hs hy))
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
