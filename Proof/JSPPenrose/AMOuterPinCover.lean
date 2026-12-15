import JSPPenrose.AMOuterPinSeries
import JSPPenrose.AMOuterPinPanel
import JSPPenrose.AMOuterAxisPlate
import JSPPenrose.AMOuterAtlas

/-! Capture an arbitrary accumulation sequence by a smooth coordinate panel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

open Sheets
open Inverse Higher
variable {E : Set SpatialPoint} {B : ℕ → Set SpatialPoint} {p z : SpatialPoint}
    {A C : Seq} {a b c : Field} {x y : ℕ → SpatialPoint}
    {i j u v : ℕ → ℕ} {e l : I} {r R ρ s α δ : ℝ}
    {d : SpatialPoint →L[ℝ] ℝ}

variable {F G : Seq} {g f : Field} {D : Background} {ν t : ℕ → ℝ} {J : Axis} {K : ℝ}


variable {Ξ : Family}

def Panels (B : ℕ → Set SpatialPoint) (p : SpatialPoint) : Prop :=
  ∀ {i : ℕ → ℕ} {x : ℕ → SpatialPoint}, Tendsto i atTop atTop →
    Tendsto x atTop (𝓝 p) → (∀ n, x n ∈ B (i n)) →
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ e r A a, Panel p B (i ∘ u) e r A a ∧
      ∀ᶠ n in atTop, A n (x (u n)) = 0

theorem panel_axis (h : Series D Ξ (rotate J) p x F ν t R K)
    (hx : Tendsto x atTop (𝓝 p))
    (hb : ∀ n, ∀ z ∈ ball (x n) R, F n z = F n (x n) → z ∈ B (i n)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ e r A a, Panel p B (i ∘ u) e r A a ∧
      ∀ᶠ n in atTop, A n (x (u n)) = 0 := by
  obtain ⟨r,hr⟩ := radius_exists (h.window 0).positive (h.window 0).constant
  choose G h0 hg using fun n => (h.window n).inverse hr
  have ha := half_pos hr.pos
  have har := half_lt_self hr.pos
  obtain ⟨u,hu,g,hs,hz,ht,hd⟩ := h.limit hr hg h0 ha har
  refine ⟨u,hu,J.1,r/2/4,_,_,panel (i:=i ∘ u) J.1 (sign_abs J.2) ha
    (hx.comp hu.tendsto_atTop) hz (hs _ (mem_ball_self ha))
    (fun n z h' => (hg (u n) _ (ball_subset_ball har.le h')).1)
    (fun n z h' => (at_of_open (hg (u n)) isOpen_ball (ball_subset_ball har.le h')).derivative)
    ht hd ?_,Eventually.of_forall fun _ => section_centre _ _ _ (h0 _)⟩
  intro n z h' he
  have hzr : z ∈ ball 0 r := ball_subset_ball har.le h'
  rw [← axis_site J _ _ he]
  exact hb _ _ (branch_bounds (h.window _) hr (hg (u n)) (h0 _) hzr).1 (axis_value (hg _) hzr he)

structure Cover (B : ℕ → Set SpatialPoint) (D : Background) (Ξ : Family) (p : SpatialPoint)
    (F : Seq) (ν t h : ℕ → ℝ) (R K : ℝ) : Prop where
  positive : 0 < R
  constant : 0 < K
  orth : Normalized D p
  sym : ∀ᶠ y in 𝓝 p, Sym (invAt D y)
  damping : Null (closedBall p R) Ξ
  small : ∀ n, |t n| ≤ 1
  height : ∀ n, |t n * h n| ≤ 1
  viscosity : ∀ n, 0 ≤ ν n
  smooth : ∀ n, ∀ z ∈ ball p R, Germ (F n) z
  level : ∀ n, ∀ z ∈ ball p R, z ∈ B n ↔ F n z = h n
  steep : ∀ᶠ n in atTop, ∀ z ∈ ball p R, z ∈ B n →
    1 ≤ d₁ (grad (F n) z) (grad (F n) z)
  curvature : ∀ᶠ n in atTop, ∀ z ∈ ball p R, |F n z - h n| ≤ 1 → origCurv (F n) z ≤ K^2
  equation : ∀ n, ∀ z ∈ ball p R, |F n z - h n| ≤ 1 → chartPDE (vary D Ξ n) (F n) (ν n) (t n) z
  decay : ∀ j : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ z ∈ ball p R, |F n z - h n| ≤ 1 →
    ν n * Real.sqrt (Wsq eye (grad (F n) z))^j ≤ C

theorem Cover.zone (H : Cover B D Ξ p F ν t h R K) (J : Axis) :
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

theorem Cover.capture (H : Cover B D Ξ p F ν t h R K) : Panels B p := by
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
  have hseq : Series D (extract Ξ j) (rotate J) p y (F ∘ j) (ν ∘ j) (t ∘ j) r K := by
    refine ⟨hz,(H.damping.extract hj).subset (closedBall_subset_closedBall hR),hnear,?_,?_,fun n => H.small _,fun n => H.viscosity _,?_,?_⟩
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
  obtain ⟨w,hw,e,b,A,a,hp,hh'⟩ := panel_axis hseq hy hB
  exact ⟨ψ ∘ w,hψ.comp hw,e,b,A,a,hp,hh'⟩

end Pinning

end JSPPenrose.AMOuter.Curvature
