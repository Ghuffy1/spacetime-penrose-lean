import JSPPenrose.AMOuterMinLower
import JSPPenrose.AMOuterMinThreshold

/-! Arbitrarily fine simultaneous height sampling for a varying sequence of optimal cuts. -/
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
    {u v f g a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Chart Curvature Curvature.Pinning
variable {x y : SpatialPoint} {r A e : ℝ} {Λ : ℕ → Set M} {ρ : ℕ → ℝ}

structure Sampling (D : SmoothInitialData M) (K : Set M) (c : SmoothCoordinateChart M)
    (x : SpatialPoint) (r A : ℝ) (Λ : ℕ → Set M) (ρ : ℕ → ℝ) where
  ε : ℕ → ℝ
  small : ∀ n, ε n ≤ 1
  vanishes : Lim ε 0
  get : ∀ n, Sample D K c x r A (Λ n) (ε n) n
  domain : Domain D K c x r
  good : ∀ n, Good (get n) (ρ n)
  positive : ∀ n, 0 < ρ n
  decay : Lim ρ 0

theorem Domain.sampling (h : Domain D K c x r) (hs : Samples D K c x r A e)
    (he : 0 < e) (hE : ∀ n, Optimal D (Λ n)) (hρ : ∀ n, 0 < ρ n) (hl : Lim ρ 0) :
    Nonempty (Sampling D K c x r A Λ ρ) := by
  choose d hd ht using fun n => h.threshold (hE n).1 (hρ n) A
  let ε := fun n => min (ρ n) (min 1 (min e (d n)))
  have hp (n : ℕ) : 0 < ε n := lt_min (hρ n) (lt_min one_pos (lt_min he (hd n)))
  have hb (n : ℕ) : ε n ≤ ρ n ∧ ε n ≤ 1 ∧ ε n ≤ e ∧ ε n ≤ d n := by
    simp only [← le_min_iff]; exact le_rfl
  have hh : Lim ε 0 := squeeze_zero (fun n => (hp n).le) (fun n => (hb n).1) hl
  let f := fun n => Classical.choice (hs _ (hE n) (ε n) (hp n) (hb n).2.2.1 n)
  exact ⟨⟨ε,fun n => (hb n).2.1,hh,f,h,fun n => ht n (f n) (hb n).2.2.2,hρ,hl⟩⟩

namespace Sampling
variable (S : Sampling D K c x r A Λ ρ)

def F : Seq := fun n => (S.get n).field

def h : ℕ → ℝ := fun n => (S.get n).z

def viscosity : ℕ → ℝ := fun n => (S.get n).ν

theorem panels (t : ℝ) (ht : |t| ≤ 4) : Panels (levels S.F S.h t) x := by
  intro i y hi hy hb
  exact S.domain.panels S.vanishes S.small S.get ht hi hy hb

theorem net [SigmaCompactSpace M] :
    Net (background c D) x S.F S.viscosity S.h ρ (A+3) := by
  have hn := normalized S.domain.center S.domain.norm
  obtain ⟨b,hb,hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (positive_near hn)
  have hr := S.domain.pos
  have hr' := half_le_self hr.le
  refine ⟨hn,S.positive,S.decay,min b (r/2),by positivity,Eventually.of_forall fun n =>
    ⟨fun z hz => (S.get n).double_lower S.domain (S.small n)
      (closedBall_subset_closedBall ((min_le_right _ _).trans hr') hz)
      (hb' (closedBall_subset_closedBall (min_le_left _ _) hz)),
      fun z hz => (S.good n z (ball_subset_closedBall
        (ball_subset_ball (min_le_right _ _) hz))).1⟩⟩

end Sampling

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
