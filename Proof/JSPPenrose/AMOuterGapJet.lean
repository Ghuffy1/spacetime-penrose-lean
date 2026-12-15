import JSPPenrose.AMOuterCylinder

/-! At blow-up scales the extrinsic cutoff has a constant limiting two-jet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

variable {h d f : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r R a e m ν : ℕ → ℝ}
    {A B U : V₂} {T : V₃} {w y N : V₁} {l : ℝ}

def gapRatio (p : SpatialPoint) (R a : ℕ → ℝ) (f : Seq) (x : ℕ → SpatialPoint)
    (r : ℕ → ℝ) (L : ℕ → Plane) (h : Seq) : Seq :=
  fun n z => (gap p (R n) (a n) (f n) (localMap x r L h n z) /
    gap p (R n) (a n) (f n) (x n))^2

theorem Patch.gapRatio (S : Patch L h d A T y B w l U N)
    (H : ∀ n, Aligned (f n) (x n) (r n) (L n) (h n))
    (hx : ∀ i, Lim (fun n => x n i) (p i)) (hr : Lim r 0)
    (ha : Lim (fun n => f n (x n) - a n) 0)
    (hm : ∀ n, 0 < gap p (R n) (a n) (f n) (x n))
    (hs : Lim (fun n => r n / gap p (R n) (a n) (f n) (x n)) 0) :
    J₂ (Curvature.gapRatio p R a f x r L h) 1 0 0 := by
  have hk := J₂.sum fun i => (S.offset i).mul
    (((J₂.fixed 2).mul ((J₂.const (hx i)).sub (J₂.fixed (p i)))).add
      ((J₂.const hr).mul (S.offset i)))
  have ht := S.time.mul (((J₂.fixed 2).mul (J₂.const ha)).sub ((J₂.const hr).mul S.time))
  have hj := (J₂.fixed 1).sub ((J₂.const hs).zero_mul (hk.sub ht))
  have he := hj.mul hj
  refine (he.rewrite (by simp) (by simp) ?_).congr ?_
  · ext; simp [ot]
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [(H n).onGraph.eqn] with z hz
    rw [Curvature.gapRatio]
    have hp := hm n
    unfold gap at hp ⊢
    rw [margin_position,hz]
    field_simp
    <;> ring

theorem restricted_localMax (n : ℕ)
    (H : Aligned (f n) (x n) (r n) (L n) (h n))
    (hs : IsLocalMax (restricted p (R n) (a n) (e n) (f n)) (x n)) :
    IsLocalMax (weightedTest h (angle h (vseq L) (aseq L)) (vseq L) e
       (gapRatio p R a f x r L h) n) 0 := by
  have G := H.onGraph
  have hp : 0 < num (L n) (grad (h n) 0) := H.num_pos
  have hc := (atPoint_smooth (X:=position x r L h) (germ_position H.reg)).continuousAt
  have he : localMap x r L h n 0 = x n := centre_value H.height
  have hh : ∀ᶠ y in 𝓝 (localMap x r L h n 0), restricted p (R n) (a n) (e n) (f n) y ≤
      restricted p (R n) (a n) (e n) (f n) (localMap x r L h n 0) := by rw [he]; exact hs
  filter_upwards [G.near,G.pos_near hp,hc.eventually hh] with z hz hk hb
  change weightedTest _ _ _ _ _ _ z ≤ weightedTest _ _ _ _ _ _ 0
  rw [hz.test_value hk,G.test_value hp]
  have hy := mul_le_mul_of_nonneg_left hb (sq_nonneg (r n / gap p (R n) (a n) (f n) (x n)))
  unfold restricted at hy
  unfold gapRatio
  convert hy using 1 <;> ring

end JSPPenrose.AMOuter.Curvature
