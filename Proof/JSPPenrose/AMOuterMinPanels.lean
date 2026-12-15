import JSPPenrose.AMOuterMinCurvature
import JSPPenrose.AMOuterPinCover
import JSPPenrose.AMOuterAtlasBounds

/-! Panel compactness for all central levels of a steep minimizing sequence. -/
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
variable {x : SpatialPoint} {r A t : ℝ}
    {Λ : ℕ → Set M} {e : ℕ → ℝ}

def Sample.level {n : ℕ} (s : Sample D K c x r A E ε n) (t : ℝ) : Set SpatialPoint :=
  {y | s.field y = s.z + t}

def coefficients (P : ∀ n, Sample D K c x r A (Λ n) (e n) n) : Family :=
  fun i j n => (background c (P n).data).K i j

theorem Domain.null (h : Domain D K c x r) (he : Lim e 0)
    (P : ∀ n, Sample D K c x r A (Λ n) (e n) n) :
    Null (closedBall x r) (coefficients P) :=
  Null.of_damped (fun i j n _ hz => tensor_germ (P n).data (h.chart hz) i j) he
    (show Tendsto (fun n : ℕ => n) atTop atTop from tendsto_id) (fun n => (P n).damped)

theorem Domain.panels (h : Domain D K c x r) (he : Lim e 0) (h1 : ∀ n, e n ≤ 1)
    (P : ∀ n, Sample D K c x r A (Λ n) (e n) n) (ht : |t| ≤ 4) :
    Panels (fun n => (P n).level t) x := by
  obtain ⟨R,B,k,hR,hR',hB,H⟩ := h.curvature A
  have hn := normalized h.center h.norm
  obtain ⟨b,hb,hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds x hR) (upper_inv hn))
  have hs : closedBall x b ⊆ closedBall x r := fun _ hy =>
    ball_subset_closedBall (ball_subset_ball (show R ≤ r by linarith) (hb' hy).1)
  have hh : Cover (fun n => (P n).level t) (background c D) (coefficients P) x
      (fun n => (P n).field) (fun n => (P n).ν) (fun n => (P n).m)
      (fun n => (P n).z + t) b B := by
    refine ⟨hb,hB,hn,?_,(h.null he P).subset hs,?_,?_,fun n => (P n).approx.visc.le,
      fun n _ hy => (P n).germ h (hs (ball_subset_closedBall hy)),
      fun _ _ _ => Iff.rfl,?_,?_,?_,?_⟩
    · filter_upwards [c.chart.open_target.mem_nhds h.center] with y hy using inv_sym D hy
    · intro n
      rw [abs_of_pos (P n).approx.cap]
      exact (P n).approx.small.trans (h1 n)
    · intro n
      exact ((P n).approx.close _ (by simpa only [add_sub_cancel_left] using ht)).trans (h1 n)
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n h2 y hy hz
      have hy' := hs (ball_subset_closedBall hy)
      apply lower_slope (D:=D) (h.chart hy') (hb' (ball_subset_closedBall hy)).2 (P n).approx.smooth
      have hv : (P n).u (c.chart.symm y) = (P n).z + t := hz
      exact (show (2:ℝ) ≤ n by exact_mod_cast h2).trans
        ((P n).approx.steep _ (interior_subset (h.core _ hy'))
          (by rw [hv,add_sub_cancel_left]; exact ht)).le
    · filter_upwards [he.eventually (ge_mem_nhds hR),eventually_ge_atTop k] with n hε hk y hy _
      exact H (P n) hε hk y (hb' (ball_subset_closedBall hy)).1
    · exact fun n _ hy _ => ((P n).solution h (hs (ball_subset_closedBall hy))).2.2
    · intro j
      refine ⟨3^j,?_⟩
      filter_upwards [eventually_ge_atTop j] with n hk y hy _
      have hy' := hs (ball_subset_closedBall hy)
      exact coordinate_viscosity (h.chart hy') (h.diag _ hy') (P n).approx.smooth
        (P n).approx.visc.le hk (((P n).approx.high _ (interior_subset (h.core _ hy'))).trans (h1 n))
  intro i y hi hy hb
  exact hh.capture hi hy hb

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
