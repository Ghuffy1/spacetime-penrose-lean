import JSPPenrose.AMOuterMinDomain
import JSPPenrose.AMOuterPinCurvature

/-! Uniform second fundamental form bounds for the approximating graphs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Chart Curvature Curvature.Pinning
variable {x y : SpatialPoint} {r A R : ℝ} {n : ℕ}

def Sample.field (s : Sample D K c x r A E ε n) : Field := s.u ∘ c.chart.symm

def Sample.data (s : Sample D K c x r A E ε n) := coreData D s.approx.unit s.δ

theorem Domain.center (h : Domain D K c x r) : x ∈ c.chart.target :=
  h.chart (mem_closedBall_self h.pos.le)

theorem Sample.germ (s : Sample D K c x r A E ε n)
    (h : Domain D K c x r) (hy : y ∈ closedBall x r) : Germ s.field y :=
  scalar_germ (h.chart hy) s.approx.smooth

theorem Sample.solution (s : Sample D K c x r A E ε n)
    (h : Domain D K c x r) (hy : y ∈ closedBall x r) :
    SolutionAt (background c s.data) s.field s.ν s.m y :=
  Chart.solution (D:=s.data) (h.chart hy) s.approx.smooth
    ((coreData_equation D s.approx.unit s.δ).mpr (s.approx.equation _ (h.core _ hy)))

theorem Sample.on_ball (s : Sample D K c x r A E ε n)
    (h : Domain D K c x r) (hR : R ≤ r) :
    OnBall (background c s.data) x (max A (3*A)) R s.field s.ν s.m := by
  have ht := closedBall_subset_closedBall (x:=x) hR
  refine ⟨s.approx.cap,s.approx.visc,s.approx.visc5,fun _ hy => s.germ h (ht hy),
    fun _ hy => s.solution h (ht hy),?_,?_⟩
  · exact fun _ hy => (s.bounded _ (mem_image_of_mem _ (ht hy))).1.trans (le_max_left _ _)
  · intro z hz
    exact (coordinate_slope (h.chart (ht hz)) (h.diag _ (ht hz)) s.approx.smooth s.approx.cap.le).trans
      ((mul_le_mul_of_nonneg_left (s.bounded _ (mem_image_of_mem _ (ht hz))).2
        (by norm_num : (0:ℝ) ≤ 3)).trans (le_max_right _ _))

theorem Domain.curvature (h : Domain D K c x r) (A : ℝ) :
    ∃ (R B : ℝ) (k : ℕ), 0 < R ∧ 2*R ≤ r ∧ 0 < B ∧
      ∀ {E ε n} (s : Sample D K c x r A E ε n), ε ≤ R → k ≤ n →
        ∀ y ∈ ball x R, origCurv s.field y ≤ B^2 := by
  obtain ⟨d,L,k,hd,hd',hL,H⟩ := uniform_curvature (half_pos h.pos) (normalized h.center h.norm)
    (closedBall_mem_nhds x h.pos) (max A (3*A))
  have ht : 2*d ≤ r := by linarith
  refine ⟨d,L+1,k,hd,ht,by positivity,?_⟩
  intro E ε n s he hn y hy
  have hc := H (background c s.data).K s.field s.ν s.m
    (fun i j _ hz => tensor_germ s.data (h.chart hz) i j)
    (fun i j w hw z hz => (s.damped i j w (hw.trans hn) z hz).trans he)
    (s.on_ball h ht) (s.approx.small.trans he) y hy
  have hg := (size_data (s.germ h (closedBall_subset_closedBall
    (show d ≤ r by linarith) (ball_subset_closedBall hy)))).2.1
  nlinarith only [hc,hg,hL,sq_nonneg L]

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
