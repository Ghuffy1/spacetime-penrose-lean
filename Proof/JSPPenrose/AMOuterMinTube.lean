import JSPPenrose.AMOuterMinSeries

/-! A single converging smooth panel captures every nearby point of the essential interface. -/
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

open Curvature Curvature.Pinning
variable {x : SpatialPoint} {r A R : ℝ} {Λ : ℕ → Set M} {ρ : ℕ → ℝ}
    {q : ℕ → SpatialPoint} {i : ℕ → ℕ} {e : SpatialIndex}
    {F : Seq} {f₀ : Field}

theorem close_points {y : ℕ → SpatialPoint} (hq : Tendsto q atTop (𝓝 x))
    (hρ : Lim ρ 0) (hy : ∀ n, y n ∈ ball (q n) (ρ n)) : Tendsto y atTop (𝓝 x) := by
  have hv := hρ.add (tendsto_iff_dist_tendsto_zero.mp hq)
  rw [zero_add] at hv
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_triangle (y n) (q n) x).trans
      (add_le_add_left (mem_ball.mp (hy n)).le _)) hv)

def Encloses (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (x : SpatialPoint)
    (Λ : ℕ → Set M) (ρ : ℕ → ℝ) (F : Seq) : Prop :=
  ∃ b > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x b, c.chart.symm y ∈ surface D (Λ n) →
    |F n y| ≤ 105 * ρ n

namespace Sampling
variable [SigmaCompactSpace M] (P : Sampling D K c x r A Λ ρ)

theorem tube (Q : Panel x (levels P.F P.h 0) i e R F f₀) (hi : Tendsto i atTop atTop) :
    Encloses D c x (Λ ∘ i) (ρ ∘ i) F := by
  obtain ⟨b,hb,h⟩ := P.net.tube (P.panels 1 (by norm_num)) Q hi
  have hr := P.domain.pos
  have hR := Q.pos
  let d := min (r/2) (min (R/2) (b/2))
  have hd : 0 < d := by unfold d; positivity
  have hle : d ≤ r/2 ∧ d ≤ R/2 ∧ d ≤ b/2 := by simp only [← le_min_iff]; exact le_rfl
  refine ⟨d,hd,?_⟩
  filter_upwards [h,Q.lip,(P.decay.comp hi).eventually (ge_mem_nhds hd)] with n ht hl he y hy hs
  have hmem := ball_subset_closedBall (ball_subset_ball hle.1 hy)
  obtain ⟨z,hz,hz'⟩ := (P.good _ y hmem).2 hs 1 ⟨zero_le_one,le_rfl⟩
  have he' : ρ (i n) ≤ d := he
  have hz'' : dist z x < 2*d := by
    linarith only [dist_triangle z y x,mem_ball.mp hz,mem_ball.mp hy,he']
  have hz1 : z ∈ ball x b := mem_ball.mpr (by linarith only [hz'',hle.2.2])
  have hz2 : z ∈ closedBall x R := mem_closedBall.mpr (by linarith only [hz'',hle.2.1])
  have hy2 : y ∈ closedBall x R :=
    ball_subset_closedBall (ball_subset_ball (by linarith only [hle.2.1,hR] : d ≤ R) hy)
  have hh := hl z hz2 y hy2
  rw [Real.dist_eq,abs_le] at hh
  have hu := abs_le.mp (ht z hz1 hz')
  rw [Function.comp_apply,abs_le]
  constructor <;> linarith only [hh.1,hh.2,hu.1,hu.2,mem_ball.mp hz]

theorem primary (hq : Tendsto q atTop (𝓝 x))
    (hs : ∀ᶠ n in atTop, c.chart.symm (q n) ∈ surface D (Λ n)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ e R F f₀,
      Panel x (levels P.F P.h 0) i e R F f₀ ∧ Encloses D c x (Λ ∘ i) (ρ ∘ i) F := by
  obtain ⟨j,hj,h⟩ := extraction_of_eventually_atTop
    (hs.and (hq.eventually (closedBall_mem_nhds x (half_pos P.domain.pos))))
  choose y hy hy' using fun n =>
    (P.good _ (q (j n)) (h n).2).2 (h n).1 0 ⟨le_rfl,zero_le_one⟩
  have ht := hj.tendsto_atTop
  have hv := close_points (hq.comp ht) (P.decay.comp ht) hy
  obtain ⟨k,hk,l,R,G,g,Q,_⟩ := P.panels 0 (by norm_num) ht hv hy'
  exact ⟨j ∘ k,hj.comp hk,l,R,G,g,Q,P.tube Q (hj.comp hk).tendsto_atTop⟩

end Sampling

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
