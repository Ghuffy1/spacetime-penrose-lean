import JSPPenrose.AMOuterPinGraph
import JSPPenrose.AMOuterBranchCompact

/-! Smooth compactness of inverse branches on a fixed strip for a varying family. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

open Inverse
variable {D : Background} {L : Plane} {F G : Seq} {y : ℕ → SpatialPoint}
    {f g : Field} {x p z : SpatialPoint} {r R a b C : ℝ}
    {ν t : ℕ → ℝ}


variable {Ξ : Family} {U : Set SpatialPoint}

theorem zone_vary (h : RegularZone D L U) (hΞ : Null U Ξ) (n : ℕ) :
    RegularZone (vary D Ξ n) L U :=
  ⟨⟨h.background.inv,h.background.conn,fun i j => (hΞ i j).reg n⟩,h.sym,h.norm,h.tangent⟩

structure Series (D : Background) (Ξ : Family) (L : Plane) (p : SpatialPoint) (y : ℕ → SpatialPoint)
    (F : Seq) (ν t : ℕ → ℝ) (R C : ℝ) : Prop where
  zone : RegularZone D L (closedBall p (2 * R))
  damping : Null (closedBall p (2*R)) Ξ
  nearby : ∀ n, y n ∈ ball p R
  window : ∀ n, Window L (F n) (y n) R C
  base : ∀ n, |t n * F n (y n)| ≤ 1
  param : ∀ n, |t n| ≤ 1
  visc : ∀ n, 0 ≤ ν n
  equation : ∀ n, ∀ z ∈ ball (y n) R, |F n z - F n (y n)| ≤ 1 → chartPDE (vary D Ξ n) (F n) (ν n) (t n) z
  decay : ∀ j : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ z ∈ ball (y n) R,
    |F n z - F n (y n)| ≤ 1 → ν n * Real.sqrt (Wsq eye (grad (F n) z))^j ≤ C

theorem Series.patch (h : Series D Ξ L p y F ν t R C) (hr : Radius R C r)
    (hg : ∀ n, Graph L (F n) (y n) (ball 0 r) (G n)) (h0 : ∀ n, G n 0 = 0) :
    Patched D Ξ L y F G ν t r (closedBall p (2*R)) := by
  have hb (n : ℕ) (z : SpatialPoint) (hz : z ∈ ball 0 r) :=
    branch_bounds (h.window n) hr (hg n) (h0 n) hz
  have ht (n : ℕ) (z : SpatialPoint) (hz : z ∈ ball 0 r) :
      site (y n) L (G n) z ∈ closedBall p (2*R) := by
    rw [mem_closedBall]
    linarith only [mem_ball.mp (hb n z hz).1,mem_ball.mp (h.nearby n),
      dist_triangle (site (y n) L (G n) z) (y n) p]
  refine ⟨isCompact_closedBall _ _,h.zone.background,h.damping,?_,⟨1,Eventually.of_forall h.base⟩,
    ⟨1,Eventually.of_forall h.param⟩,Eventually.of_forall ht,?_,?_⟩
  · intro i
    obtain ⟨B,hB⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn
      (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.continuousOn
    exact ⟨B,Eventually.of_forall fun n => by
      simpa [Real.norm_eq_abs] using hB _ (ball_subset_closedBall (h.nearby n))⟩
  · apply Eventually.of_forall
    intro n z hz
    have hu := at_of_open (hg n) isOpen_ball hz
    exact (zone_vary h.zone h.damping n).rotated (h.visc n) hu.graph hu.num_pos (hb n z hz).2.2.1 (ht n z hz)
      (h.equation n _ (hb n z hz).1 (hb n z hz).2.1)
  · intro j
    obtain ⟨B,hB⟩ := h.decay j
    exact ⟨B,hB.mono fun n hn z hz => (branch_weight (hg n) hz (h.visc n) j).trans
      (hn _ (hb n z hz).1 (hb n z hz).2.1)⟩

theorem Series.limit (h : Series D Ξ L p y F ν t R C) (hr : Radius R C r)
    (hg : ∀ n, Graph L (F n) (y n) (ball 0 r) (G n)) (h0 : ∀ n, G n 0 = 0)
    (ha : 0 < a) (har : a < r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Field,
      (∀ z ∈ ball 0 a, Germ g z) ∧ g 0 = 0 ∧
      TendstoUniformlyOn (G ∘ φ) g atTop (closedBall 0 a) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (G (φ n))) (fderiv ℝ g)
        atTop (ball 0 a) := by
  obtain ⟨φ,hφ,g,hs,hu,hd⟩ := (h.patch hr hg h0).limit (by linarith [hr.time])
    (branch_uniform h.window hr hg h0) (fun n z hz => (hg n z hz).1) ha har
  refine ⟨φ,hφ,g,hs,?_,hu,hd⟩
  exact tendsto_nhds_unique (hu.tendsto_at (mem_closedBall_self ha.le))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h0 _).symm))

end Pinning

end JSPPenrose.AMOuter.Curvature
