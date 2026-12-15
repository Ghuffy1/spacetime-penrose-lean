import JSPPenrose.AMOuterWindow
import JSPPenrose.AMOuterJetLimit

/-! The point-selection cutoff has flat limiting jet at the curvature scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def ratio (p : SpatialPoint) (R : ℕ → ℝ) (x : ℕ → SpatialPoint)
    (r : ℕ → ℝ) (L : ℕ → Plane) (h : Seq) : Seq :=
  fun n z => (margin p (R n) (localMap x r L h n z) / margin p (R n) (x n))^2

variable {h d : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r u t : ℕ → ℝ}
    {A B U : V₂} {T : V₃} {w y N : V₁} {l : ℝ}
variable {R e : ℕ → ℝ} {f : Seq}

theorem margin_position {z : SpatialPoint} :
    margin p (R n) (localMap x r L h n z) =
      margin p (R n) (x n) - r n * (∑ i, offset L h i n z *
        (2 * (x n i - p i) + r n * offset L h i n z)) := by
  rw [margin_expand,margin_expand]
  rw [Finset.mul_sum,sub_sub,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (x n i + r n * offset L h i n z - p i)^2 = _
  ring

theorem Patch.ratio (S : Patch L h d A T y B w l U N)
    (hx : ∀ i, Lim (fun n => x n i) (p i)) (hr : Lim r 0)
    (hm : ∀ n, 0 < margin p (R n) (x n))
    (hs : Lim (fun n => r n / margin p (R n) (x n)) 0) :
    J₂ (Curvature.ratio p R x r L h) 1 0 0 := by
  have hk := J₂.sum fun i => (S.offset i).mul
    (((J₂.fixed 2).mul ((J₂.const (hx i)).sub (J₂.fixed (p i)))).add
      ((J₂.const hr).mul (S.offset i)))
  have ha := (J₂.fixed 1).sub ((J₂.const hs).zero_mul hk)
  have he := ha.mul ha
  refine (he.rewrite (by simp) (by simp) ?_).congr ?_
  · ext; simp [ot]
  · refine Eventually.of_forall fun n => Eventually.of_forall fun z => ?_
    rw [Curvature.ratio,margin_position]
    have hp := hm n
    field_simp
    <;> ring

theorem weighted_localMax (n : ℕ)
    (H : Aligned (f n) (x n) (r n) (L n) (h n))
    (hs : IsLocalMax (localized p (R n) (e n) (f n)) (x n)) :
    IsLocalMax (weightedTest h (angle h (vseq L) (aseq L)) (vseq L) e
       (ratio p R x r L h) n) 0 := by
  have G := H.onGraph
  have hp : 0 < num (L n) (grad (h n) 0) := H.num_pos
  have hc := (atPoint_smooth (X:=position x r L h) (germ_position H.reg)).continuousAt
  have he : localMap x r L h n 0 = x n := centre_value H.height
  have hh : ∀ᶠ y in 𝓝 (localMap x r L h n 0), localized p (R n) (e n) (f n) y ≤
      localized p (R n) (e n) (f n) (localMap x r L h n 0) := by rw [he]; exact hs
  filter_upwards [G.near,G.pos_near hp,hc.eventually hh] with z hz hk hb
  change weightedTest _ _ _ _ _ _ z ≤ weightedTest _ _ _ _ _ _ 0
  rw [hz.test_value hk,G.test_value hp]
  have hy := mul_le_mul_of_nonneg_left hb (sq_nonneg (r n / margin p (R n) (x n)))
  unfold localized at hy
  unfold ratio
  convert hy using 1 <;> ring

end JSPPenrose.AMOuter.Curvature
