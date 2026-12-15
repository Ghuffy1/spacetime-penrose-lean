import JSPPenrose.EndKomarFlux
import JSPPenrose.LocalCoordinateIntegral

/-! Lift a Euclidean test, constant across the missing core, to compact support on the physical manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

variable {g : E → ℝ} {c : ℝ}

structure FlatTest (g : E → ℝ) (L c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  flat : ∀ z : E, ‖z‖ < L → g z = c

namespace FlatTest
variable (h : FlatTest g L c) (D : Plateau e R L)

def lifted (e : AsymptoticEnd X) (g : E → ℝ) (c : ℝ) (x : X) :=
  open Classical in if x ∈ e.chart.source then g (e.chart x) else c

omit [T2Space X] in
lemma on_end (g : E → ℝ) (c : ℝ) (hx : x ∈ e.chart.source) :
    lifted e g c =ᶠ[𝓝 x] g ∘ e.chart := by
  filter_upwards [e.chart.open_source.mem_nhds hx] with z hz
  simp [lifted,hz]

include h D
omit [T2Space X] in
lemma on_core (hx : x ∉ e.chart.source) : lifted e g c =ᶠ[𝓝 x] fun _ => c := by
  filter_upwards [D.core _ hx] with z hz
  by_cases h' : z ∈ e.chart.source
  · exact (on_end g c h').self_of_nhds.trans (h.flat _ (hz h'))
  simp [lifted,h']

omit [T2Space X] in
lemma reg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (lifted e g c) := by
  intro z
  by_cases hz : z ∈ e.chart.source
  · exact (h.smooth.contMDiff.contMDiffAt.comp z
      (e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds hz))).congr_of_eventuallyEq
        (on_end g c hz)
  exact contMDiffAt_const.congr_of_eventuallyEq (h.on_core D hz)

omit [T2Space X] in
lemma boundary (hx : x ∈ (𝓡∂ 3).boundary X) : lifted e g c x = c :=
  (h.on_core D (x := x) (by rw [e.chart_source]; exact notMem_compl_iff.mpr (e.boundary_subset hx))).self_of_nhds

omit [T2Space X] in
lemma outside (hx : x ∉ e.chart.source) : mvfderiv (I := 𝓡∂ 3) (lifted e g c) x = 0 := by
  rw [mvfderiv_eq_of_eventuallyEq (h.on_core D hx),mvfderiv_const]

omit D in
lemma support [ConnectedSpace X] (B : End e d) : HasCompactSupport (lifted e g c) := by
  have h0 : ∀ᶠ y in cocompact E, g y = 0 := by
    filter_upwards [h.compact.compl_mem_cocompact] with y hy
    exact of_not_not fun ht => hy (subset_closure ht)
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp ((End.cover e).and (B.escape.eventually h0))
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro z hz
  by_contra h'
  obtain ⟨hs,he⟩ := hsub h'
  exact hz ((on_end g c hs).self_of_nhds.trans he)

omit D [T2Space X] in
lemma differential (hx : x ∈ e.chart.source) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (lifted e g c) x v =
    fderiv ℝ g (e.chart x) (push e.toSmoothCoordinateChart x v) := by
  rw [mvfderiv_eq_of_eventuallyEq (on_end g c hx),mvfderiv_comp_apply x
    (h.smooth.differentiable (by simp) _).mdifferentiableAt
    ((e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv]
  rfl

end FlatTest
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
