import JSPPenrose.AMOuterMinWidth
import JSPPenrose.AMOuterMinTube

/-! A prescribed upper bound and both phase widths can be imposed before sampling. -/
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

open Curvature Curvature.Pinning
variable {x y : SpatialPoint} {r R : ℝ} {Λ : ℕ → Set M}
    {ρ τ : ℕ → ℝ} {q : ℕ → SpatialPoint}

def DoubleWidth (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (E : Set M)
    (y : SpatialPoint) (R d : ℝ) := Wide D c E y R d ∧ Wide D c Eᶜ y R d

def Ample (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (x : SpatialPoint)
    (Λ : ℕ → Set M) (ρ : ℕ → ℝ) : Prop :=
  ∀ s > (0:ℝ), ∀ᶠ n in atTop, ∃ y R, ball y R ⊆ ball x s ∧ DoubleWidth D c (Λ n) y R (ρ n)

variable [SigmaCompactSpace M]

theorem Domain.one_scale (h : Domain D K c x r) (hE : MeasurableSet E)
    (ht : 0 < m) (hR : 0 < R) (y : SpatialPoint) :
    ∃ d > (0:ℝ), d ≤ m ∧ d ≤ R ∧
      (y ∈ closedBall x r → c.chart.symm y ∈ surface D E → DoubleWidth D c E y R d) := by
  by_cases hh : y ∈ closedBall x r ∧ c.chart.symm y ∈ surface D E
  · have hy := h.chart hh.1
    have hi := h.inside (interior_subset (h.core y hh.1))
    obtain ⟨a,ha,h₁⟩ := wide_phase hE hh.2.1 hy hi hR
    obtain ⟨b,hb,h₂⟩ := wide_phase hE.compl hh.2.2 hy hi hR
    let d := min m (min R (min a b))
    have hd : d ≤ m ∧ d ≤ R ∧ d ≤ a ∧ d ≤ b := by simp only [← le_min_iff]; exact le_rfl
    exact ⟨d,by unfold d; positivity,hd.1,hd.2.1,
      fun _ _ => ⟨h₁ _ hd.2.2.1,h₂ _ hd.2.2.2⟩⟩
  exact ⟨min m R,lt_min ht hR,min_le_left _ _,min_le_right _ _,
    fun h₁ h₂ => (hh ⟨h₁,h₂⟩).elim⟩

theorem Domain.scales (h : Domain D K c x r)
    (hΛ : ∀ n, Optimal D (Λ n)) (ht : ∀ n, 0 < τ n)
    (hq : Tendsto q atTop (𝓝 x)) (hs : ∀ᶠ n in atTop, c.chart.symm (q n) ∈ surface D (Λ n)) :
    ∃ ρ : ℕ → ℝ, (∀ n, 0 < ρ n) ∧ (∀ n, ρ n ≤ τ n) ∧ Lim ρ 0 ∧ Ample D c x Λ ρ := by
  let a := fun n : ℕ => 1/((n:ℝ)+1)
  have ha : Lim a 0 := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ρ hp hb hc hd using fun n => h.one_scale (hΛ n).1 (ht n)
    (show 0 < a n by unfold a; positivity) (q n)
  refine ⟨ρ,hp,hb,squeeze_zero (fun n => (hp n).le) hc ha,?_⟩
  intro s hs'
  filter_upwards [hq.eventually (closedBall_mem_nhds x h.pos),hs,
    hq.eventually (ball_mem_nhds x (half_pos hs')),ha.eventually (gt_mem_nhds (half_pos hs'))]
    with n hn hs' hq' ha'
  refine ⟨q n,a n,?_,hd n hn hs'⟩
  intro z hz
  have h₀ : a n < s/2 := ha'
  exact mem_ball.mpr ((dist_triangle _ (q n) _).trans_lt
    (by linarith only [mem_ball.mp hz,hq',h₀]))

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
