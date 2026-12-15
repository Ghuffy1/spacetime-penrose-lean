import JSPPenrose.AMOuterRotatedJet
import JSPPenrose.AMOuterAllOrders
import JSPPenrose.AMOuterUniformLimit

/-! Smooth compactness from rotated graph data, the base C² bound, and viscosity decay. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x y : ℕ → SpatialPoint} {q k : ℕ}
    {F G : Seq} {D : Background} {L : Plane} {P : Perturbation}
    {u t ν : ℕ → ℝ} {T U : Set SpatialPoint}

variable {r : ℝ}

theorem GraphPatch.admissible (h : GraphPatch D L y F G ν t r U) :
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
  have hP : RatedPerturb S x (q+1) (q+3) (liftData D L (y ∘ φ) (F ∘ φ) (G ∘ φ) (t ∘ φ)) :=
    hg.perturb (y:=y ∘ φ) (L:=L) (isCompact_closedBall 0 r)
      (hx.mono fun _ hn => ball_subset_closedBall hn) hy h.compact h.background
      (hp.mono fun _ hn => hn.1 _ hn.2)
      (bounded S (K:=B) (hφ.eventually hB)) (bounded S (K:=C) (hφ.eventually hC))
  have hd : ∀ᶠ n in atTop, liftAngle (G ∘ φ) L n (x n) ≠ 0 :=
    he.mono fun _ hn => hn.angle.ne'
  have hn (j : ℕ) : Weight S 0
      (fun n => ν (φ n) / liftAngle (G ∘ φ) L n (x n)^j) := by
    obtain ⟨K,hK⟩ := h.angular j
    exact bounded S (K:=K) (((hφ.eventually hK).and hx).mono fun _ hn => hn.1 _ hn.2)
  have hl : ∀ᶠ n in atTop, 1/2 ≤
      lengthSq (liftData D L (y ∘ φ) (F ∘ φ) (G ∘ φ) (t ∘ φ)) (G ∘ φ) n (x n) := by
    filter_upwards [he] with n h'
    unfold liftData
    rw [length_eq]
    exact h'.length
  refine ⟨asMat (liftOp D L (y ∘ φ) (F ∘ φ) (G ∘ φ) (ν ∘ φ) (t ∘ φ)),_,
    rated_equation (L:=L) (ν:=ν ∘ φ) hg hP (hg.angle L) hd hn hl ?_,?_⟩
  · filter_upwards [hj,hx] with n h' hm
    filter_upwards [isOpen_ball.mem_nhds hm] with z hz
    exact RotatedJet.equation (y:=y ∘ φ) (F:=F ∘ φ) (G:=G ∘ φ) (ν:=ν ∘ φ)
      (t:=t ∘ φ) (n:=n) (h' z hz)
  · exact he.mono fun n h' => RotatedJet.coefficient (y:=y ∘ φ) (F:=F ∘ φ)
      (G:=G ∘ φ) (ν:=ν ∘ φ) (t:=t ∘ φ) (n:=n) h'

theorem GraphPatch.limit (h : GraphPatch D L y F G ν t r U)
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

end Higher

end JSPPenrose.AMOuter.Curvature
