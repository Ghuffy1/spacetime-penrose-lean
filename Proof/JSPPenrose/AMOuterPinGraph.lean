import JSPPenrose.AMOuterPinRated
import JSPPenrose.AMOuterGraphCompact

/-! Compactness of uniformly bounded inverse graphs for smoothly vanishing pinning tensors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

abbrev movingData (D : Background) (Ξ : Family) (L : Plane) (y : ℕ → SpatialPoint) (F G : Seq)
    (t : ℕ → ℝ) :=
  moving D Ξ (fun _ => L) G y (fun _ => 1) (fun n => t n * F n (y n)) t

structure Patched (D : Background) (Ξ : Family) (L : Plane) (y : ℕ → SpatialPoint)
    (F G : Seq) (ν t : ℕ → ℝ) (r : ℝ) (U : Set SpatialPoint) : Prop where
  compact : IsCompact U
  background : RegularBackground D U
  damping : Null U Ξ
  centres : ∀ i, ∃ C, ∀ᶠ n in atTop, |y n i| ≤ C
  pressure : ∃ C, ∀ᶠ n in atTop, |t n * F n (y n)| ≤ C
  capillary : ∃ C, ∀ᶠ n in atTop, |t n| ≤ C
  image : ∀ᶠ n in atTop, ∀ z ∈ ball 0 r, site (y n) L (G n) z ∈ U
  jets : ∀ᶠ n in atTop, ∀ z ∈ ball 0 r, RotatedJet (vary D Ξ n) L (y n) (F n) (G n) (ν n) (t n) z
  angular : ∀ j : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ z ∈ ball 0 r,
    |ν n / num L (grad (G n) z)^j| ≤ C


variable {S : Scale} {x y : ℕ → SpatialPoint} {q k : ℕ}
    {F G : Seq} {D : Background} {L : Plane} {Ξ : Family}
    {u t ν : ℕ → ℝ} {T U : Set SpatialPoint} {r : ℝ}


abbrev movingOp (D : Background) (Ξ : Family) (L : Plane) (y : ℕ → SpatialPoint)
    (F G : Seq) (ν t : ℕ → ℝ) :=
  principal (movingData D Ξ L y F G t) G (liftAngle G L) (fun _ => L.v) ν

theorem op_length {n : ℕ} {z : SpatialPoint}
    (h : RotatedJet (vary D Ξ n) L (y n) (F n) (G n) (ν n) (t n) z) :
    1/2 ≤ lengthSq (movingData D Ξ L y F G t) G n z := by
  change 1/2 ≤ lengthSq (liftData D L y F G t) G n z
  unfold liftData
  rw [length_eq]
  exact h.length

theorem op_coefficient {n : ℕ} {z : SpatialPoint}
    (h : RotatedJet (vary D Ξ n) L (y n) (F n) (G n) (ν n) (t n) z) :
    Higher.coercive (asMat (movingOp D Ξ L y F G ν t) n z) (1/32) :=
  RotatedJet.coefficient (D:=vary D Ξ n) (F:=F) (G:=G) (y:=y) (ν:=ν) (t:=t) (n:=n) h

theorem op_equation {n : ℕ} {z : SpatialPoint}
    (h : RotatedJet (vary D Ξ n) L (y n) (F n) (G n) (ν n) (t n) z) :
    Curvature.equation (movingOp D Ξ L y F G ν t) G n z =
      force (movingData D Ξ L y F G t) G (liftAngle G L) (fun _ => L.v) ν n z :=
  RotatedJet.equation (D:=vary D Ξ n) (F:=F) (G:=G) (y:=y) (ν:=ν) (t:=t) (n:=n) h

theorem Patched.admissible (h : Patched D Ξ L y F G ν t r U) :
    Admissible G (ball 0 r) (1/32) := by
  intro φ x hφ hx S q hg
  have hj := hφ.eventually h.jets
  have he := (hj.and hx).mono fun n hn => hn.1 (x n) hn.2
  have hp := (hφ.eventually h.image).and hx
  have hy (i : I) : Weight S 0 (fun n => y (φ n) i) := by
    obtain ⟨C,hC⟩ := h.centres i
    exact bounded S (K:=C) (hφ.eventually hC)
  obtain ⟨B,hB⟩ := h.pressure
  obtain ⟨C,hC⟩ := h.capillary
  have hP : RatedPerturb S x (q+1) (q+3) (movingData D (extract Ξ φ) L (y ∘ φ) (F ∘ φ) (G ∘ φ) (t ∘ φ)) :=
    rated_moving hg (y:=y ∘ φ) (L:=L) (isCompact_closedBall 0 r)
      (hx.mono fun _ hn => ball_subset_closedBall hn) hy h.compact h.background (h.damping.extract hφ)
      (hp.mono fun _ hn => hn.1 _ hn.2)
      (bounded S (K:=B) (hφ.eventually hB)) (bounded S (K:=C) (hφ.eventually hC))
  have hd : ∀ᶠ n in atTop, liftAngle (G ∘ φ) L n (x n) ≠ 0 :=
    he.mono fun _ hn => hn.angle.ne'
  have hn (j : ℕ) : Weight S 0
      (fun n => ν (φ n) / liftAngle (G ∘ φ) L n (x n)^j) := by
    obtain ⟨K,hK⟩ := h.angular j
    exact bounded S (K:=K) (((hφ.eventually hK).and hx).mono fun _ hn => hn.1 _ hn.2)
  have hl : ∀ᶠ n in atTop, 1/2 ≤
      lengthSq (movingData D (extract Ξ φ) L (y ∘ φ) (F ∘ φ) (G ∘ φ) (t ∘ φ)) (G ∘ φ) n (x n) := by
    exact he.mono fun n hn => op_length (Ξ:=extract Ξ φ) (D:=D) (L:=L) (F:=F ∘ φ) (G:=G ∘ φ)
      (y:=y ∘ φ) (ν:=ν ∘ φ) (t:=t ∘ φ) (n:=n) hn
  refine ⟨asMat (movingOp D (extract Ξ φ) L (y ∘ φ) (F ∘ φ) (G ∘ φ) (ν ∘ φ) (t ∘ φ)),_,
    rated_equation (L:=L) (ν:=ν ∘ φ) hg hP (hg.angle L) hd hn hl ?_,?_⟩
  · filter_upwards [hj,hx] with n h' hm
    filter_upwards [isOpen_ball.mem_nhds hm] with z hz
    exact op_equation (Ξ:=extract Ξ φ) (D:=D) (L:=L) (y:=y ∘ φ) (F:=F ∘ φ) (G:=G ∘ φ) (ν:=ν ∘ φ)
      (t:=t ∘ φ) (n:=n) (h' z hz)
  · exact he.mono fun n h' => op_coefficient (Ξ:=extract Ξ φ) (D:=D) (L:=L) (y:=y ∘ φ) (F:=F ∘ φ)
      (G:=G ∘ φ) (ν:=ν ∘ φ) (t:=t ∘ φ) (n:=n) h'

theorem Patched.limit (h : Patched D Ξ L y F G ν t r U)
    (h1 : r ≤ 1) (hu : Uniform G 2 (ball 0 r))
    (hg : ∀ n, ∀ z ∈ ball 0 r, Germ (G n) z)
    {a : ℝ} (ha : 0 < a) (har : a < r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Field,
      (∀ z ∈ ball 0 a, Germ g z) ∧
      TendstoUniformlyOn (G ∘ φ) g atTop (closedBall 0 a) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (G (φ n))) (fderiv ℝ g)
        atTop (ball 0 a) :=
  compact_limit (fun n z hz => hg n z (closedBall_subset_ball har hz))
    (all_orders h.admissible (by norm_num) h1 (Eventually.of_forall hg) hu ha har)

end Pinning

end JSPPenrose.AMOuter.Curvature
