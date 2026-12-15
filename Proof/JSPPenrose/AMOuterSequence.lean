import JSPPenrose.AMOuterBlowup

/-! Sequential exclusion for normalized maxima on shrinking balls. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

open Metric

variable {L : ℕ → Plane} {h f : Seq} {e r R ν m : ℕ → ℝ} {x : ℕ → SpatialPoint}
    {D : Background} {p : SpatialPoint}

theorem exclude_sequence (HD : Normalized D p)
    (H : ∀ n, Aligned (f n) (x n) (r n) (L n) (h n))
    (hs : ∀ n, ∀ᶠ z in 𝓝 (x n), SolutionAt D (f n) (ν n) (m n) z)
    (hx : ∀ i, Lim (fun n => x n i) (p i)) (hr : Lim r 0)
    (hu : Lim (fun n => r n * m n * f n (x n)) 0)
    (ht : Lim (fun n => r n ^ 2 * m n) 0)
    (hd : Lim (fun n => r n ^ 2 * m n / cosine (grad (f n) (x n))) 0)
    (hv : Lim (fun n => ν n / cosine (grad (f n) (x n)) ^ 4) 0)
    (hn : ∀ n, intensity (L n) (h n) = 1) (he : Lim e 0) (hp : ∀ n, 0 < e n)
    (hm : ∀ n, 0 < margin p (R n) (x n)) (hw : Lim (fun n => r n / margin p (R n) (x n)) 0)
    (hmax : ∀ n, IsLocalMax (localized p (R n) (e n) (f n)) (x n)) : False := by
  let b := baseBlend e (angle h (vseq L) (aseq L))
  have h0 (n : ℕ) : 0 ≤ b n := blend_nonneg (hp n) _
  have h1 (n : ℕ) : b n ≤ 1 := blend_le_one (hp n) _
  obtain ⟨⟨⟨A,T⟩,⟨y,C⟩,⟨U,N⟩,⟨w,l⟩,B⟩,σ,hσ,hz⟩ := sample_exists hn h0 h1
  have ha := hσ.tendsto_atTop
  have Z : Arrives (L ∘ σ) (h ∘ σ) (baseBlend (e ∘ σ) (angle (h ∘ σ) (vseq (L ∘ σ)) (aseq (L ∘ σ))))
      A T y C U N w l B := hz
  exact Z.excluded (x:=x ∘ σ) (r:=r ∘ σ) (R:=R ∘ σ) (f:=f ∘ σ)
    (m:=m ∘ σ) (ν:=ν ∘ σ) HD (fun n => H (σ n)) (fun n => hs (σ n))
    (fun i => (hx i).comp ha) (hr.comp ha) (hu.comp ha) (ht.comp ha)
    (hd.comp ha) (hv.comp ha) (fun n => hn (σ n)) (he.comp ha)
    (fun n => hp (σ n)) (fun n => hm (σ n)) (hw.comp ha) (fun n => hmax (σ n))

structure OnBall (D : Background) (p : SpatialPoint) (K R : ℝ) (f : Field) (ν m : ℝ) : Prop where
  mass : 0 < m
  visc : 0 < ν
  small : ν ≤ m^5
  reg : ∀ z ∈ closedBall p R, Germ f z
  pde : ∀ z ∈ closedBall p R, SolutionAt D f ν m z
  height : ∀ z ∈ closedBall p R, |m * f z| ≤ K
  slope : ∀ z ∈ closedBall p R, m / cosine (grad f z) ≤ K

theorem locations {K : ℝ} (h : ∀ n, OnBall D p K (R n) (f n) (ν n) (m n))
    (hx : ∀ n, x n ∈ ball p (R n)) (hR : Lim R 0) :
    (∀ n, ∀ᶠ z in 𝓝 (x n), SolutionAt D (f n) (ν n) (m n) z) ∧
      (∀ i, Lim (fun n => x n i) (p i)) ∧ Lim (fun n => margin p (R n) (x n)) 0 := by
  have hd : Lim (fun n => dist (x n) p) 0 :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.mp (hx n)).le) hR
  have ht : Tendsto x atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.mpr hd
  refine ⟨?_,fun i => (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.continuousAt.tendsto.comp ht,?_⟩
  · intro n
    filter_upwards [isOpen_ball.mem_nhds (hx n)] with z hz
    exact (h n).pde z (ball_subset_closedBall hz)
  · have he := (hR.pow 2).sub (hd.pow 2)
    rw [sub_self] at he
    exact he

end JSPPenrose.AMOuter.Curvature
