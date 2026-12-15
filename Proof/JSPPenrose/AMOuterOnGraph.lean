import JSPPenrose.AMOuterPrincipalFrame
import JSPPenrose.AMOuterCoordinates

/-! Differentiation in the tangent and original graph coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {h : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r : ℕ → ℝ} {f : Field}

abbrev localMap (x : ℕ → SpatialPoint) (r : ℕ → ℝ) (L : ℕ → Plane)
    (h : Seq) (n : ℕ) := atPoint (position x r L h) n

structure OnGraph (f : Field) (x : ℕ → SpatialPoint) (r : ℕ → ℝ)
    (L : ℕ → Plane) (h : Seq) (n : ℕ) (p : SpatialPoint) : Prop where
  rad : r n ≠ 0
  high : Germ (h n) p
  base : Germ f (localMap x r L h n p)
  eqn : ∀ᶠ z in 𝓝 p, f (localMap x r L h n z) = f (x n) - r n * time L h n z

theorem germ_position (hs : Germ (h n) p) (k : I) : Germ (position x r L h k n) p :=
  (germ_const _ _).add ((germ_const _ _).mul ((line_germ _ _).add ((germ_const _ _).mul hs)))

theorem germ_time (hs : Germ (h n) p) : Germ (time L h n) p :=
  (line_germ _ _).add ((germ_const _ _).mul hs)

theorem OnGraph.near (G : OnGraph f x r L h n p) :
    ∀ᶠ z in 𝓝 p, OnGraph f x r L h n z := by
  have he : ContDiffAt ℝ ∞ (localMap x r L h n) p := atPoint_smooth (germ_position G.high)
  filter_upwards [G.high.near,he.continuousAt.eventually G.base.near,
    eventually_eventually_nhds.mpr G.eqn] with z hz hk hu
  exact ⟨G.rad,hz,hk,hu⟩

theorem pd_pull {F : Field} (hs : Germ (h n) p) (hf : Germ F (localMap x r L h n p)) (i : I) :
    pd i (fun z => F (localMap x r L h n z)) p =
      r n * d₁ (axes (L n) (grad (h n) p) i) (grad F (localMap x r L h n p)) := by
  rw [pd_atPoint (germ_position hs) hf]
  unfold d₁
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ * der (position x r L h k) i n p = _
  rw [pd_position x r hs]
  change pd k F (localMap x r L h n p) * (r n * axis L h i k n p) =
    r n * (axis L h i k n p * pd k F (localMap x r L h n p))
  ring

theorem OnGraph.first (G : OnGraph f x r L h n p) (i : I) :
    d₁ (axes (L n) (grad (h n) p) i) (grad f (localMap x r L h n p)) +
      ((L n).v i + (L n).a * der h i n p) = 0 := by
  have he := (pd_congr (f:=fun z => f (localMap x r L h n z))
    (g:=fun z => f (x n) - r n * time L h n z) G.eqn i).self_of_nhds
  rw [pd_pull G.high G.base,pd_sub (germ_const _ _) ((germ_const _ _).mul (germ_time G.high)),
    pd_mul (germ_const _ _) (germ_time G.high),pd_const,pd_const] at he
  have ht := pd_time (L:=L) G.high i
  unfold der at ht
  rw [ht] at he
  apply (mul_eq_zero.mp (show r n * (d₁ (axes (L n) (grad (h n) p) i)
      (grad f (localMap x r L h n p)) + ((L n).v i + (L n).a * der h i n p)) = 0 from ?_)).resolve_left G.rad
  unfold der
  linarith

theorem OnGraph.slope (G : OnGraph f x r L h n p) :
    graphSlope (L n) (grad (h n) p) (grad f (localMap x r L h n p)) := by
  intro i
  have he := G.first i
  rw [axes,d₁_add_left,d₁_smul_left] at he
  unfold grad der at *
  linarith

theorem axis_germ (hs : Germ (h n) p) (i k : I) : Germ (axis L h i k n) p :=
  (germ_const _ _).add ((hs.pdiff i).mul (germ_const _ _))

theorem axis_der (hs : Germ (h n) p) (i j k : I) :
    pd j (axis L h i k n) p = sf h i j n p * (L n).n k := by
  unfold axis der
  rw [pd_add (germ_const _ _) ((hs.pdiff i).mul (germ_const _ _)),
    pd_mul (hs.pdiff i) (germ_const _ _),pd_const,pd_const]
  simp [sf,der]

end JSPPenrose.AMOuter.Curvature
