import JSPPenrose.AMOuterAxisPlate

/-! From the local strip estimates to a selectable family of smooth transverse disks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

open Inverse Higher
variable {E : Set SpatialPoint} {B : ℕ → Set SpatialPoint} {p z : SpatialPoint}
    {A C : Seq} {a b c : Field} {x y : ℕ → SpatialPoint}
    {i j u v : ℕ → ℕ} {e l : I} {r R ρ s α δ : ℝ}
    {d : SpatialPoint →L[ℝ] ℝ}

variable {F : Seq} {D : Background} {ν t h : ℕ → ℝ} {J : Axis} {K : ℝ}

structure Atlas (B : ℕ → Set SpatialPoint) (D : Background) (p : SpatialPoint)
    (F : Seq) (ν t h : ℕ → ℝ) (R K : ℝ) : Prop where
  positive : 0 < R
  constant : 0 < K
  orth : Normalized D p
  sym : ∀ᶠ y in 𝓝 p, Sym (invAt D y)
  small : ∀ n, |t n| ≤ 1
  height : ∀ n, |t n * h n| ≤ 1
  viscosity : ∀ n, 0 ≤ ν n
  smooth : ∀ n, ∀ z ∈ ball p R, Germ (F n) z
  level : ∀ n, ∀ z ∈ ball p R, z ∈ B n ↔ F n z = h n
  steep : ∀ᶠ n in atTop, ∀ z ∈ ball p R, z ∈ B n →
    1 ≤ d₁ (grad (F n) z) (grad (F n) z)
  curvature : ∀ᶠ n in atTop, ∀ z ∈ ball p R, |F n z - h n| ≤ 1 → origCurv (F n) z ≤ K^2
  equation : ∀ n, ∀ z ∈ ball p R, |F n z - h n| ≤ 1 → chartPDE D (F n) (ν n) (t n) z
  decay : ∀ j : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ z ∈ ball p R, |F n z - h n| ≤ 1 →
    ν n * Real.sqrt (Wsq eye (grad (F n) z))^j ≤ C

theorem Atlas.zone (H : Atlas B D p F ν t h R K) (J : Axis) :
    ∃ r > 0, 2 * r ≤ R ∧ RegularZone D (rotate J) (closedBall p (2*r)) := by
  obtain ⟨a,ha,hh⟩ := regular_zone H.orth H.sym (rotate J)
  let r := min R a / 2
  have hR := H.positive
  have hh' : 2*r ≤ a := by unfold r; linarith [min_le_right R a]
  have he := closedBall_subset_closedBall (x:=p) hh'
  refine ⟨r,by unfold r; positivity,by unfold r; linarith [min_le_left R a],?_⟩
  exact ⟨⟨fun i j y hy => hh.background.inv i j y (he hy),
    fun i j k y hy => hh.background.conn i j k y (he hy),
    fun i j y hy => hh.background.K i j y (he hy)⟩,fun y hy => hh.sym y (he hy),
    fun y hy => hh.norm y (he hy),fun y hy => hh.tangent y (he hy)⟩

theorem Atlas.capture (H : Atlas B D p F ν t h R K) : Captures B p := by
  intro i x hi hx hb
  have hs : ∀ᶠ n in atTop, 1 ≤ d₁ (grad (F (i n)) (x n)) (grad (F (i n)) (x n)) := by
    filter_upwards [hi.eventually H.steep,hx.eventually (ball_mem_nhds p H.positive)]
      with n hn hz using hn _ hz (hb n)
  obtain ⟨J,u,hu,hJ⟩ := transverse_subsequence (v:=fun n => grad (F (i n)) (x n)) hs
  obtain ⟨r,hr,hR,hz⟩ := H.zone J
  obtain ⟨v,hv,hh⟩ := extraction_of_eventually_atTop
    (((hx.comp hu.tendsto_atTop).eventually (ball_mem_nhds p hr)).and
      ((hi.comp hu.tendsto_atTop).eventually H.curvature))
  let ψ := u ∘ v
  let j := i ∘ ψ
  let y := x ∘ ψ
  have hψ := hu.comp hv
  have hj : Tendsto j atTop atTop := hi.comp hψ.tendsto_atTop
  have hy : Tendsto y atTop (𝓝 p) := hx.comp hψ.tendsto_atTop
  have hnear (n : ℕ) : y n ∈ ball p r := (hh n).1
  have hsm (n : ℕ) : y n ∈ ball p R := ball_subset_ball (by linarith : r ≤ R) (hnear n)
  have he (n : ℕ) : F (j n) (y n) = h (j n) := (H.level _ _ (hsm n)).mp (hb _)
  have ht (n : ℕ) : ball (y n) r ⊆ ball p R := by
    intro z hz
    rw [mem_ball]
    linarith only [dist_triangle z (y n) p,mem_ball.mp hz,mem_ball.mp (hnear n),hR]
  have hseq : Higher.Sequence D (rotate J) p y (F ∘ j) (ν ∘ j) (t ∘ j) r K := by
    refine ⟨hz,hnear,?_,?_,fun n => H.small _,fun n => H.viscosity _,?_,?_⟩
    · intro n
      refine ⟨hr,H.constant,fun z hz => H.smooth _ _ (ht n hz),?_,?_,?_⟩
      · intro z hz h'
        apply (hh n).2 z (ht n hz)
        change |F (j n) z - F (j n) (y n)| ≤ 1 at h'
        rw [he] at h'
        exact h'
      · rw [rotate_denom]; exact (hJ (v n)).1
      · rw [rotate_denom]; exact (hJ (v n)).2
    · intro n
      change |t (j n) * F (j n) (y n)| ≤ 1
      rw [he]; exact H.height _
    · intro n z hz h'
      apply H.equation _ _ (ht n hz)
      change |F (j n) z - F (j n) (y n)| ≤ 1 at h'
      rwa [he] at h'
    · intro m
      obtain ⟨C,hC⟩ := H.decay m
      refine ⟨C,?_⟩
      filter_upwards [hj.eventually hC] with n hn z hz h'
      apply hn z (ht n hz)
      change |F (j n) z - F (j n) (y n)| ≤ 1 at h'
      rwa [he] at h'
  have hB (n : ℕ) (z : SpatialPoint) (hz : z ∈ ball (y n) r)
      (hf : (F ∘ j) n z = (F ∘ j) n (y n)) : z ∈ B (j n) :=
    (H.level _ _ (ht n hz)).mpr (hf.trans (he n))
  obtain ⟨w,hw,e,b,A,a,hp,hh'⟩ := capture_axis hseq hy hB
  exact ⟨ψ ∘ w,hψ.comp hw,e,b,A,a,hp,hh'⟩

end Sheets

end JSPPenrose.AMOuter.Curvature
