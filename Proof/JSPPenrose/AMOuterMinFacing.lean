import JSPPenrose.AMOuterMinOrient
import JSPPenrose.AMOuterMinScales

/-! Extracting consistently oriented panels on the two sides of a converging interface. -/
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
variable {x : SpatialPoint} {r R s σ A : ℝ} {Λ : ℕ → Set M}
    {ρ τ : ℕ → ℝ} {q : ℕ → SpatialPoint} {Z : ℕ → Set SpatialPoint}
    {i : ℕ → ℕ} {e : SpatialIndex} {G : Seq} {a₀ : Field}

structure Facing (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (x : SpatialPoint)
    (Λ : ℕ → Set M) (ρ : ℕ → ℝ) (G : Seq) (a : Field) (e : SpatialIndex) (σ R s : ℝ) :
    Prop where
  panel : ∃ Z i, Panel x Z i e R G a
  small : 0 < s
  sign : |σ| = 1
  positive : ∀ n, 0 < ρ n
  decay : Lim ρ 0
  apart : ∀ᶠ n in atTop, Apart D c (Λ n) x s (105*ρ n) (G n) σ
  encloses : Encloses D c x Λ ρ G

theorem face (h : Domain D K c x r) (hΛ : ∀ n, Optimal D (Λ n))
    (hp : ∀ n, 0 < ρ n) (hl : Lim ρ 0) (hw : Ample D c x Λ ρ)
    (Q : Panel x Z i e R G a₀) (hb : Encloses D c x Λ ρ G) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ σ s, Facing D c x (Λ ∘ j) (ρ ∘ j) (G ∘ j) a₀ e σ R s := by
  obtain ⟨b,hb,he⟩ := hb
  let s := min (b/12) (min (r/12) R)
  have hr := h.pos
  have hR := Q.pos
  have hs : 0 < s := by unfold s; positivity
  have hh : s ≤ b/12 ∧ s ≤ r/12 ∧ s ≤ R := by simp only [← le_min_iff]; exact le_rfl
  have ht : ball x (12*s) ⊆ c.chart.target :=
    (ball_subset_ball (by linarith only [hh.2.1] : 12*s ≤ r)).trans
      (ball_subset_closedBall.trans h.chart)
  have hx := Q.limit.tendsto_at (mem_closedBall_self hR.le)
  rw [Q.zero] at hx
  have ha : ∀ᶠ n in atTop, ∃ σ : ℝ, |σ| = 1 ∧ Apart D c (Λ n) x s (105*ρ n) (G n) σ := by
    filter_upwards [hw s hs,he,Q.lip,hl.eventually (gt_mem_nhds (show 0 < s/105 by positivity)),
      hx.eventually (closedBall_mem_nhds 0 hs)] with n hn hen hlip ht' hx'
    obtain ⟨y,t,hy,hu,hv⟩ := hn
    have ht'' : ρ n < s/105 := ht'
    have P : Passage D c (Λ n) x e s (105*ρ n) (G n) := by
      have hx'' : G n x ∈ closedBall (0:ℝ) s := hx'
      rw [mem_closedBall,Real.dist_eq,sub_zero] at hx''
      refine ⟨(hΛ n).1,hs,by linarith only [ht''],hx'',ht,?_,Q.affine n,?_⟩
      · exact fun y hy => hen _ (ball_subset_ball (by linarith only [hh.1] : 12*s ≤ b) hy)
      · exact fun y hy z hz => hlip _ (closedBall_subset_closedBall hh.2.2 hy)
          _ (closedBall_subset_closedBall hh.2.2 hz)
    exact P.from_width hy hu hv
  obtain ⟨σ,j,hσ,hj,ha'⟩ := constant_orientation ha
  have hj' := hj.tendsto_atTop
  exact ⟨j,hj,σ,s,⟨_,_,Q.subseq hj'⟩,hs,hσ,fun n => hp _,hl.comp hj',
    Eventually.of_forall ha',b,hb,hj'.eventually he⟩

variable [SigmaCompactSpace M]

theorem Domain.facing (h : Domain D K c x r) (hs : Samples D K c x r A m)
    (hm : 0 < m) (hΛ : ∀ n, Optimal D (Λ n)) (ht : ∀ n, 0 < τ n)
    (hq : Tendsto q atTop (𝓝 x)) (hb : ∀ᶠ n in atTop, c.chart.symm (q n) ∈ surface D (Λ n)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ ρ G a e σ R s, (∀ n, ρ n ≤ τ (i n)) ∧
      Facing D c x (Λ ∘ i) ρ G a e σ R s := by
  obtain ⟨ρ,hp,hd,hl,hw⟩ := h.scales hΛ ht hq hb
  obtain ⟨P⟩ := h.sampling hs hm hΛ hp hl
  obtain ⟨i,hi,e,R,G,a,Q,hb'⟩ := P.primary hq hb
  have hi' := hi.tendsto_atTop
  obtain ⟨j,hj,σ,s,H⟩ := face h (fun n => hΛ (i n)) (fun n => hp (i n)) (hl.comp hi')
    (fun t ht => hi'.eventually (hw t ht)) Q hb'
  exact ⟨i ∘ j,hi.comp hj,_,_,_,_,_,_,_,fun n => hd _,H⟩

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
